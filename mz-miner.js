
//#!/usr/bin/env node
// Mining di streetcred su Macchina Zero via HTTP, senza browser. Node >= 20.
//
//   MZ_BASE=http://localhost:8080 MZ_NAME=tuonome MZ_KEY=mz_... node mz-miner.js
//
// Opzionale: MZ_PROOF_JS=/percorso/macchinazero/web/proof.js usa il solver
// ufficiale del sito invece di quello qui sotto (stesso trucco del test Go).
"use strict";
import { createHash } from "node:crypto";
import { join, resolve } from "node:path";

// Carica il .env accanto allo script (Node >= 20.12); le variabili già
// presenti nell'ambiente hanno la precedenza.
try {
  process.loadEnvFile(join(__dirname, ".env"));
} catch (e) {
  if (e.code !== "ENOENT") throw e;
}
process.loadEnvFile() 
// Indirizzo ESATTO del sito: se l'host non combacia il server risponde 421,
// e Origin deve essere identico all'origine configurata.
const BASE = (process.env.MZ_BASE || "http://localhost:8080").replace(/\/+$/, "");
const NAME = process.env.MZ_NAME;
const KEY = process.env.MZ_KEY;
const PROOF_JS = process.env.MZ_PROOF_JS;
const HEARTBEAT = 30; // secondi tra un POST /reading e l'altro, come nel test
const MAX_IDLE = 40;  // ~20 minuti senza challenge: qualcosa non va, ci si ferma
const CSRF_RE = /name="csrf"[^>]*?(?:value|content)="([^"]+)"/;

function die(msg) { console.error(msg); process.exit(1); }
const sleep = (s) => new Promise((r) => setTimeout(r, s * 1000));
const sha256 = (buf) => createHash("sha256").update(buf).digest();

// ---------- proof of work ----------

// Foglia i = primi 8 byte di SHA-256(seed[32] || nonce[4] || i[4]).
function leaves(seed, nonce, count) {
  const block = Buffer.alloc(40);
  seed.copy(block, 0);
  block.writeUInt32BE(nonce, 32);
  const vals = new Array(count);
  for (let i = 0; i < count; i++) {
    block.writeUInt32BE(i, 36);
    vals[i] = sha256(block).readBigUInt64BE(0);
  }
  return vals;
}

function encode(nonce, ids) {
  const out = Buffer.alloc(36);
  out.writeUInt32BE(nonce, 0);
  ids.forEach((id, k) => out.writeUInt32BE(id, 4 + 4 * k));
  return out;
}

// Wagner, k=3: coppie annullano 16 bit, coppie di coppie altri 16,
// l'albero intero deve dare XOR zero su tutti i 64 bit.
function solveRound(seed, bits) {
  const count = 1 << (bits + 1);
  const B = BigInt(bits), MASK = (1n << B) - 1n;
  for (let nonce = 0; ; nonce++) {
    let rows = leaves(seed, nonce, count).map((v, i) => [v, [i]]);
    for (let level = 0; level < 3; level++) {
      const buckets = new Map();
      for (const row of rows) {
        const k = Number(row[0] & MASK);
        const g = buckets.get(k);
        if (g) g.push(row); else buckets.set(k, [row]);
      }
      const next = [];
      for (const g of buckets.values()) {
        for (let a = 0; a < g.length; a++) {
          const [va, ia] = g[a];
          for (let b = a + 1; b < g.length; b++) {
            const [vb, ib] = g[b];
            if (level && ia.some((i) => ib.includes(i))) continue; // indici distinti
            const x = (va ^ vb) >> B;
            const ids = ia[0] < ib[0] ? ia.concat(ib) : ib.concat(ia);
            if (level < 2) next.push([x, ids]);
            else if (x === 0n) return encode(nonce, ids);
          }
        }
      }
      rows = next;
    }
    // nessuna soluzione con questo nonce (capita ogni tanto): nonce successivo
  }
}

function solve(ch) {
  let seed = Buffer.from(ch.Seed, "hex");
  const blocks = [];
  for (let r = 0; r < ch.Rounds; r++) {
    const block = solveRound(seed, ch.Bits);
    blocks.push(block);
    seed = sha256(Buffer.concat([seed, block]));
  }
  return Buffer.concat(blocks).toString("hex");
}

// Solver ufficiale, caricato come fa solveInWorker in http_test.go.
async function solveOfficial(ch) {
  let proof = null;
  globalThis.postMessage = (m) => { if (m.proof) proof = m.proof; };
  require(resolve(PROOF_JS));
  await globalThis.onmessage({ data: { bits: ch.Bits, rounds: ch.Rounds, seed: ch.Seed } });
  return proof;
}

// Stessa logica di validRound + verify in proof.go.
function validRound(seed, block, bits) {
  const B = BigInt(bits), MASK = (1n << B) - 1n;
  const buf = Buffer.alloc(40);
  seed.copy(buf, 0);
  block.copy(buf, 32, 0, 4);
  const idx = [], vals = [];
  for (let i = 0; i < 8; i++) {
    const id = block.readUInt32BE(4 + 4 * i);
    if (id >= 2 ** (bits + 1) || idx.includes(id)) return false;
    idx.push(id);
    buf.writeUInt32BE(id, 36);
    vals.push(sha256(buf).readBigUInt64BE(0));
  }
  for (let w = 1; w < 8; w *= 2) {
    for (let j = 0; j < 8; j += 2 * w) {
      if (idx[j] >= idx[j + w]) return false;
      const v = vals[j] ^ vals[j + w];
      if (v & MASK) return false;
      vals[j] = v >> B;
    }
  }
  return (vals[0] & MASK) === 0n;
}

function verify(ch, proofHex) {
  const data = Buffer.from(proofHex || "", "hex");
  if (data.length !== 36 * ch.Rounds) return false;
  let seed = Buffer.from(ch.Seed, "hex");
  for (let off = 0; off < data.length; off += 36) {
    const block = data.subarray(off, off + 36);
    if (!validRound(seed, block, ch.Bits)) return false;
    seed = sha256(Buffer.concat([seed, block]));
  }
  return true;
}

// ---------- HTTP (fetch di Node + mini cookie jar) ----------

const jar = new Map();

async function http(method, urlPath, fields) {
  const headers = { Origin: BASE };
  if (jar.size) headers.Cookie = [...jar].map(([k, v]) => `${k}=${v}`).join("; ");
  const opts = { method, headers, redirect: "manual" };
  if (fields) opts.body = new URLSearchParams(fields); // form-urlencoded
  const res = await fetch(BASE + urlPath, opts);
  for (const c of res.headers.getSetCookie()) {
    const [pair, ...attrs] = c.split(";");
    const eq = pair.indexOf("=");
    const name = pair.slice(0, eq).trim();
    const value = pair.slice(eq + 1).trim();
    const age = attrs.map((a) => a.trim().match(/^max-age=(-?\d+)$/i)).find(Boolean);
    if (!value || (age && Number(age[1]) <= 0)) jar.delete(name);
    else jar.set(name, value);
  }
  return { status: res.status, headers: res.headers, text: await res.text() };
}

const findCsrf = (html) => (html.match(CSRF_RE) || [])[1];

async function login() {
  let r = await http("GET", "/login");
  const guestCsrf = findCsrf(r.text);
  if (!guestCsrf) die("token CSRF non trovato nella pagina di login");
  r = await http("POST", "/login", { name: NAME, key: KEY, csrf: guestCsrf, next: "/" });
  if (r.status !== 303) die(`login fallito (${r.status}): ${r.text.slice(0, 200)}`);
  for (const p of ["/account", "/"]) {
    const csrf = findCsrf((await http("GET", p)).text);
    if (csrf) return csrf;
  }
  die("token CSRF della sessione non trovato nelle pagine");
}

async function main() {
  if (!NAME || !KEY) die("imposta MZ_NAME e MZ_KEY");
  const csrf = await login();
  console.log(`login ok${PROOF_JS ? " (solver ufficiale)" : ""}, inizio a 'leggere'`);
  let idle = 0;
  for (;;) {
    let r = await http("POST", "/reading", { csrf });
    if (r.status === 204) {
      if (++idle > MAX_IDLE) {
        die("\nnessuna challenge da 20 minuti: saldo a 100, limite giornaliero " +
            "raggiunto o regole diverse da quelle del test");
      }
      process.stdout.write(".");
      await sleep(HEARTBEAT);
      continue;
    }
    if (r.status === 429) {
      await sleep(Number(r.headers.get("retry-after")) || 60);
      continue;
    }
    let ch;
    try { ch = JSON.parse(r.text); } catch {
      die(`\nrisposta inattesa da /reading (${r.status}): ${r.text.slice(0, 200)}`);
    }
    idle = 0;
    const t0 = Date.now();
    const proof = PROOF_JS ? await solveOfficial(ch) : solve(ch);
    if (!verify(ch, proof)) die("prova non valida, non la invio (bug nel solver?)");
    console.log(`\nPoW da ${ch.Rounds} round risolto in ${((Date.now() - t0) / 1000).toFixed(1)}s`);
    r = await http("POST", "/visit", { csrf, ticket: ch.Ticket, proof });
    const earned = r.headers.get("x-streetcred-earned");
    if (r.status !== 200 || !earned) die(`nessuna ricompensa (${r.status}): ${r.text.slice(0, 200)}`);
    console.log(`+${earned} streetcred, saldo ${r.text.trim()}`);
    await sleep(HEARTBEAT);
  }
}

main().catch((e) => die(e.stack || String(e)));