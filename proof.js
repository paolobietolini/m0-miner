// Fixed-length, single-block SHA-256 in a dedicated worker. WebCrypto handles
// chaining, but one asynchronous call per leaf would dominate the solve time.
const K = new Uint32Array([
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2,
]);
const rotr = (x, n) => (x >>> n) | (x << (32 - n));

function leaf(w, i, lo, hi) {
  w[9] = i;
  for (let j = 16; j < 64; j++) {
    const x = w[j-15], y = w[j-2];
    const s = rotr(x,7) ^ rotr(x,18) ^ (x >>> 3);
    const t = rotr(y,17) ^ rotr(y,19) ^ (y >>> 10);
    w[j] = w[j-16] + s + w[j-7] + t;
  }
  let a=0x6a09e667, b=0xbb67ae85, c=0x3c6ef372, d=0xa54ff53a;
  let e=0x510e527f, f=0x9b05688c, g=0x1f83d9ab, h=0x5be0cd19;
  for (let j = 0; j < 64; j++) {
    const s = rotr(e,6) ^ rotr(e,11) ^ rotr(e,25);
    const t = rotr(a,2) ^ rotr(a,13) ^ rotr(a,22);
    const u = h + s + ((e & f) ^ (~e & g)) + K[j] + w[j];
    const v = t + ((a & b) ^ (a & c) ^ (b & c));
    h=g; g=f; f=e; e=(d+u)|0; d=c; c=b; b=a; a=(u+v)|0;
  }
  lo[i] = b + 0xbb67ae85;
  hi[i] = a + 0x6a09e667;
}

// A row is a 64-bit XOR plus the indices in its subtree. Keep two flat
// buffers and reuse them over rounds. If one fills, retry with a new nonce.
function solver(bits) {
  const size = 1 << bits, mask = size - 1, limit = 3 * size;
  const table = () => ({
    lo: new Uint32Array(limit), hi: new Uint32Array(limit),
    ids: new Uint32Array(limit * 4)
  });
  const a = table(), b = table();
  const head = new Int32Array(size), next = new Int32Array(limit);
  const w = new Uint32Array(64);
  w[10] = 0x80000000;
  w[15] = 40 * 8;

  return function solve(seed) {
    const view = new DataView(seed.buffer);
    for (let i=0; i<8; i++) w[i] = view.getUint32(i*4);
    for (let nonce=0; ; nonce++) {
      w[8] = nonce;
      let src = a, dst = b, count = 2 * size;
      for (let i=0; i<count; i++) {
        leaf(w,i,src.lo,src.hi);
        src.ids[4*i] = i;
      }
      for (let width=1; width<=4; width*=2) {
        head.fill(-1);
        let n=0;
        for (let i=0; i<count && n<limit; i++) {
          const bucket = src.lo[i] & mask;
          next[i] = head[bucket];
          head[bucket] = i;
          pairs: for (let j=next[i]; j>=0 && n<limit; j=next[j]) {
            const low = src.lo[i] ^ src.lo[j], high = src.hi[i] ^ src.hi[j];
            const x = (low >>> bits) | (high << (32-bits));
            if (width===4 && (x & mask)!==0) continue;
            const ids = src.ids;
            for (let l=0; l<width; l++)
              for (let r=0; r<width; r++)
                if (ids[4*i+l]===ids[4*j+r]) continue pairs;
            const [u,v] = ids[4*i]<ids[4*j] ? [4*i,4*j] : [4*j,4*i];
            if (width===4) {
              const data = new DataView(new ArrayBuffer(36));
              data.setUint32(0,nonce);
              for (let k=0; k<4; k++) {
                data.setUint32(4+k*4,ids[u+k]);
                data.setUint32(20+k*4,ids[v+k]);
              }
              return new Uint8Array(data.buffer);
            }
            dst.lo[n] = x;
            dst.hi[n] = high >>> bits;
            for (let k=0; k<width; k++) {
              dst.ids[4*n+k]=ids[u+k];
              dst.ids[4*n+width+k]=ids[v+k];
            }
            n++;
          }
        }
        count=n;
        [src,dst]=[dst,src];
      }
    }
  };
}

onmessage = async ({data}) => {
  const solve = solver(+data.bits);
  let seed = Uint8Array.from(data.seed.match(/../g), h => parseInt(h,16));
  let proof = '';
  for (let round=1; round<=data.rounds; round++) {
    const block = solve(seed);
    proof += Array.from(block, n => n.toString(16).padStart(2,'0')).join('');
    postMessage({round});
    if (round<data.rounds) {
      seed = new Uint8Array(await crypto.subtle.digest('SHA-256',new Uint8Array([...seed,...block])));
    }
  }
  postMessage({proof});
};
