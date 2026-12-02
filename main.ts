// Nonogram solver: exact line-DP propagation, probing, marginal-guided DFS. All budgets counted in work, never the clock. Grid: 0 unknown, 1 filled, 2 empty.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const U = 0, F = 1, E = 2;
function ps(text) {
  const ls = text.trim().split('\n');
  const [W, H] = ls[0].split(' ').map(Number);
  const cl = (s) => (s === '0' ? [] : s.split(' ').map(Number));
  const rows = [], cols = [];
  for (let y = 0; y < H; y++) rows.push(cl(ls[1 + y]));
  for (let x = 0; x < W; x++) cols.push(cl(ls[1 + H + x]));
  return { W, H, rows, cols };
}
function ls(line, clue, out, sc) {
  const L = line.length, k = clue.length;
  const A = sc.A, B = sc.B; // prefix counts of FILLED / EMPTY
  A[0] = 0; B[0] = 0;
  for (let i = 0; i < L; i++) {
    A[i + 1] = A[i] + (line[i] === F ? 1 : 0);
    B[i + 1] = B[i] + (line[i] === E ? 1 : 0);
  }
  const noF = (a, b) => A[b] - A[a] === 0;
  const noE = (a, b) => B[b] - B[a] === 0;
  const W1 = L + 1, fwd = sc.fwd, bwd = sc.bwd;
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 0; j < k; j++) bwd[j * (L + 2) + L] = 0;
  for (let i = 0; i <= L; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], base = j * W1, prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== F && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * W2, next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== F && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== F && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }
  const fl = sc.fl; // difference array over the line
  for (let i = 0; i <= L; i++) fl[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const e = s + len;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fl[s]++; fl[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fl[c];
    const canF = run > 0;
    let canE = false;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE = true; break; }
    }
    if (!canF && !canE) return false;
    out[c] = line[c] !== U ? line[c] : canF && canE ? U : canF ? F : E;
  }
  return true;
}
function pg(P, g, st, bd, dr, dc) {
  const { W, H, rows, cols } = P;
  const rD = dr || st.rD, cD = dc || st.cD;
  if (!dr) { rD.fill(1); cD.fill(1); }
  const rb = st.rb, ro = st.ro, cb = st.cb, co = st.co;
  for (;;) {
    let more = false;
    for (let t = 0; t < 2; t++) {
      const rw = t === 0, n = rw ? H : W, m = rw ? W : H;
      const dirty = rw ? rD : cD, other = rw ? cD : rD;
      const buf = rw ? rb : cb, out = rw ? ro : co, clues = rw ? rows : cols;
      for (let i = 0; i < n; i++) {
        if (!dirty[i]) continue;
        dirty[i] = 0;
        let unk = 0;
        for (let j = 0; j < m; j++) { buf[j] = g[rw ? i * W + j : j * W + i]; if (buf[j] === U) unk++; }
        if (unk === 0) continue;
        if (++st.wk > bd) return 'b';
        if (!ls(buf, clues[i], out, st)) return 'C';
        for (let j = 0; j < m; j++) {
          if (out[j] !== buf[j]) { g[rw ? i * W + j : j * W + i] = out[j]; other[j] = 1; more = true; }
        }
      }
    }
    if (!more) break;
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return 'T';
  for (let t = 0; t < 2; t++) {
    const rw = t === 0, n = rw ? H : W, m = rw ? W : H;
    const buf = rw ? rb : cb, out = rw ? ro : co, clues = rw ? rows : cols;
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < m; j++) buf[j] = g[rw ? i * W + j : j * W + i];
      if (!ls(buf, clues[i], out, st)) return 'C';
    }
  }
  return 'S';
}
function probe(P, g, st, bd, rD, cD, cap) {
  let s = pg(P, g, st, bd, rD, cD);
  if (s !== 'T') return s;
  const { W, H } = P;
  let trials = 0;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < g.length; cell++) {
      if (g[cell] !== U) continue;
      const y = (cell / W) | 0, x = cell % W;
      const tF = g.slice(); tF[cell] = F;
      const dFr = new Uint8Array(H); dFr[y] = 1;
      const dFc = new Uint8Array(W); dFc[x] = 1;
      const a = pg(P, tF, st, bd, dFr, dFc);
      if (a === 'S') { g.set(tF); return 'S'; }
      const tE = g.slice(); tE[cell] = E;
      const dEr = new Uint8Array(H); dEr[y] = 1;
      const dEc = new Uint8Array(W); dEc[x] = 1;
      const b = pg(P, tE, st, bd, dEr, dEc);
      if (b === 'S') { g.set(tE); return 'S'; }
      if (a === 'b' || b === 'b') return 'b';
      if (a === 'C' && b === 'C') return 'C';
      let changed = false;
      if (a === 'C') { g.set(tE); changed = true; }
      else if (b === 'C') { g.set(tF); changed = true; }
      else {
        for (let i = 0; i < g.length; i++) {
          if (g[i] === U && tF[i] !== U && tF[i] === tE[i]) { g[i] = tF[i]; changed = true; }
        }
        if (changed) {
          s = pg(P, g, st, bd);
          if (s !== 'T') return s;
        }
      }
      if (changed) moved = true;
      if (++trials >= (cap ?? 1/0)) return 'T';
    }
  }
  return 'T';
}
function pc(P, g, st) {
  const { W, H } = P;
  let bn = 1/0, best = -1;
  for (let t = 0; t < 2; t++) {
    const r2 = t === 0, n = r2 ? H : W, m = r2 ? W : H;
    for (let i = 0; i < n; i++) {
      let u = 0, first = -1;
      for (let j = 0; j < m; j++) {
        const c = r2 ? i * W + j : j * W + i;
        if (g[c] === U) { u++; if (first < 0) first = c; }
      }
      if (u > 0 && u < bn) { bn = u; best = first; }
    }
  }
  if (best < 0) for (let k = 0; k < g.length; k++) if (g[k] === U) { best = k; break; }
  return [best, F];
}
function sh(P, g, st, nodes, rD, cD, big) {
  if (++st.nd > nodes) return 'b';
  const { W, H } = P;
  const s = big ? pg(P, g, st, st.wb, rD, cD)
    : probe(P, g, st, st.wb, rD, cD);
  if (s === 'b') return 'b';
  if (s !== 'T') return s;
  const [cell, first] = pc(P, g, st);
  if (cell < 0) return 'C';
  const other = first === F ? E : F;
  for (const v of [first, other]) {
    const g2 = g.slice();
    g2[cell] = v;
    const rD2 = new Uint8Array(H); rD2[(cell / W) | 0] = 1;
    const cD2 = new Uint8Array(W); cD2[cell % W] = 1;
    const r = sh(P, g2, st, nodes, rD2, cD2, big);
    if (r === 'S') { g.set(g2); return 'S'; }
    if (r === 'b') return 'b';
  }
  return 'C';
}
function solve(P) {
  const { W, H } = P;
  const cells = W * H;
  const maxL = Math.max(W, H);
  const maxK = Math.max(...P.rows.map((c) => c.length), ...P.cols.map((c) => c.length));
  const st = {
    wk: 0, nd: 0, wb: 400000,
    A: new Int32Array(maxL + 1), B: new Int32Array(maxL + 1),
    fwd: new Uint8Array((maxK + 1) * (maxL + 1)),
    bwd: new Uint8Array((maxK + 1) * (maxL + 2)),
    fl: new Int32Array(maxL + 1),
    rD: new Uint8Array(H), cD: new Uint8Array(W),
    rb: new Int8Array(W), ro: new Int8Array(W),
    cb: new Int8Array(H), co: new Int8Array(H),
  };
  const g = new Int8Array(cells);
  const allR = new Uint8Array(H).fill(1), allC = new Uint8Array(W).fill(1);
  const attempt = (w1, cap, w2, nn, big) => {
    st.wk = 0; st.wb = w1;
    if (probe(P, g, st, st.wb, undefined, undefined, cap) === 'S') return;
    st.wk = 0; st.wb = w2; st.nd = 0;
    sh(P, g, st, nn, allR, allC, big);
  };
  if (cells <= 2000) attempt(400000, undefined, 1500000, 5000, false);
  else attempt(200000, 500, 200000, 3000, true);
  return g;
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const P = ps(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const g = solve(P);
  const rows = [];
  for (let y = 0; y < P.H; y++) {
    let line = '';
    for (let x = 0; x < P.W; x++) line += g[y * P.W + x] === F ? '#' : '.';
    rows.push(line);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}