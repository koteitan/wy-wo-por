// The official rule with its item tree (the expansion of omegay.cjs, notes/03-official-rule.md),
// as a module: expandTree(seq, n) and the input parser used by the lower-pair harnesses.
// The rule code was taken over from an earlier test script.
'use strict';
const fs = require('fs');
const O = require('./omegay.cjs');
const {cmp, eq, jump, mountain, nodeAt, highestBelow, rowParent, topIn, norm, degree} = O;
const coef = (a, k) => a[k] || 0;
const height = (row, R) => coef(row, R.d - 2);
function slot(R, j) { const b = R.b.slice(); while (b.length <= R.d - 2) b.push(0); b[R.d - 2] = j; for (let k = 0; k < R.d - 2; k++) b[k] = 0; return {d: R.d - 1, b: norm(b)}; }
const rkey = R => R.d + ':' + norm(R.b).join(',');
const refRow = r => coef(r, 0) > 0 ? norm([coef(r, 0) - 1, ...r.slice(1)]) : r;
function ascends(M, x, cr, S) {
  const rho = topIn(M, cr, S); if (!rho) return false;
  let a = nodeAt(M, x, refRow(rho.row));
  while (a && a.c > cr) a = rowParent(M, a);
  return !!a && a.c === cr;
}

// ---------- the rule with the item tree ----------
function expandTree(seq, n) {
  const M = mountain(seq), x0 = seq.length - 1;
  const tc = M[x0][M[x0].length - 1];
  if (tc.pc < 0 || n === 0) return null;
  const cr = tc.pc, w = x0 - cr, top = tc.row;
  let maxDeg = 0; for (const col of M) for (const nd of col) maxDeg = Math.max(maxDeg, degree(nd.row));
  const lower = [];
  for (let e = maxDeg + 3; e >= 2; e--) {
    const hi = {d: e, b: norm(top.map((v, k) => k < e - 2 ? 0 : v))};
    for (let j = 0; j < coef(top, e - 2); j++) lower.push(slot(hi, j));
  }
  const R = M.slice(0, x0), info = [];
  for (let i = 0; i <= n; i++) {
    const xs = [];
    if (i === 0) xs.push(x0); else for (let x = cr + 1; x <= (i < n ? x0 : x0 - 1); x++) xs.push(x);
    for (const x of xs) { const r = copyColumn(M, R, x, i, cr, w, x0, top, lower); R[x + w * i] = r.col; info[x + w * i] = r; }
  }
  return {M, R, info, x0, cr, w};
}
function copyColumn(M, R, x, i, cr, w, x0, top, lower) {
  const X = x + w * i, made = [], items = new Map();
  const shift = p => p >= cr ? p + w * i : p;
  const emit = (row, p, prov, path) => {
    const q = p < 0 ? -1 : shift(p);
    made.push({row, par: q < 0 ? null : highestBelow(R, q, row), prov, path, leg: p});
  };
  const run = (it, path) => {
    const {S, T, C, o, ib} = it;
    if (S.d === 1) {
      const src = nodeAt(M, x, S.b);
      if (!src) return;
      if (C) { const cs = nodeAt(M, x, C); if (!cs) throw new Error('clean copy source missing');
        emit(T.b, cs.pc >= 0 ? cs.pc : x - 1, {kind: 'clean', src: cs, ib, C, S: S.b}, path); }
      else emit(T.b, src.pc, {kind: 'plain', src, S: S.b}, path);
      return;
    }
    const tau = topIn(M, x, S);
    if (!tau) return;
    const kap = topIn(M, x0, S), rho = topIn(M, cr, S);
    const hCut = kap ? height(kap.row, S) : 0, hRoot = rho ? height(rho.row, S) : 0, hTop = height(tau.row, S);
    const asc = ascends(M, x, cr, S);
    const e = S.d === 2 ? 1 : 0, list = [];
    let kase, gen = 0;
    if (!asc) {
      if (C || o || ib) throw new Error('clean copy of a non-ascending region');
      kase = 1;
      for (let j = 0; j <= hTop; j++) list.push({S: slot(S, j), T: slot(T, j), C: null, o: 0, ib: false});
    } else if (!C) {
      const lift = (hCut - hRoot) * i;
      if (!ib) {
        kase = 2;
        for (let j = 0; j <= hTop + lift; j++) {
          if (j < hRoot) list.push({S: slot(S, j), T: slot(T, j), C: null, o: 0, ib: false});
          else if (j < hRoot + lift + e) list.push({S: slot(S, hRoot), T: slot(T, j), C: rho.row, o: 0, ib: j > hRoot});
          else list.push({S: slot(S, j - lift), T: slot(T, j), C: null, o: 0, ib: i !== 0 && j === hRoot + lift});
        }
      } else {
        kase = 3;
        const b = topIn(R, cr + w * i, T), hB = b ? height(b.row, T) : 0;
        const tgt = i === 0 ? hTop : hB + hTop;
        for (let j = hRoot; j <= tgt; j++) {
          if (j < hB + hRoot + e) list.push({S: slot(S, hRoot), T: slot(T, j - hRoot), C: rho.row, o: 0, ib: true});
          else list.push({S: slot(S, j - hB), T: slot(T, j - hRoot), C: null, o: 0, ib: j === hB + hRoot});
        }
      }
    } else {
      kase = 4;
      const cs = nodeAt(M, x, C);
      if (!cs) throw new Error('clean copy source missing');
      if (cs.pc >= 0) { for (let a = cs; a.c > cr; gen++) { a = nodeAt(M, a.pc, C); if (!a) throw new Error('generation chain leaves the row'); } }
      else gen = x - cr;
      const b = topIn(R, cr + w * i, T), hB = b ? height(b.row, T) : 0;
      const tgt = i === 0 ? hTop : hB + gen - o;
      if (!ib && (!b || o)) throw new Error('clean copy without a boundary node');
      for (let j = 0; j <= tgt; j++) {
        const oo = Math.max(j - hB + o, 0);
        if (ib) list.push({S: slot(S, hRoot), T: slot(T, j), C, o: oo, ib: true});
        else if (j < hRoot) list.push({S: slot(S, j), T: slot(T, j), C: null, o: 0, ib: false});
        else list.push({S: slot(S, hRoot), T: slot(T, j), C, o: oo, ib: j > hRoot});
      }
    }
    items.set(rkey(T), {S, T, C, o, ib, d: S.d, kase, hTop, hRoot, gen, n: list.length, rho: !!rho});
    list.forEach((c, j) => run(c, path.concat([[rkey(T), j]])));
  };
  lower.forEach((S, k) => run({S, T: S, C: null, o: 0, ib: false}, [['L', k]]));
  const xa = x === x0 ? cr : x;
  for (const nd of M[xa]) if (cmp(nd.row, top) >= 0) emit(nd.row, nd.pc, {kind: 'upper', src: nd}, [['U', 0]]);
  const col = made.map((m, k) => ({c: X, k, row: m.row, value: null, pc: m.par ? m.par.c : -1, pk: m.par ? m.par.k : -1, prov: m.prov, path: m.path, leg: m.leg, x, i}));
  for (let k = 1; k < col.length; k++) if (cmp(col[k - 1].row, col[k].row) >= 0) throw new Error('rows not increasing');
  return {col, items, x, i};
}

function inputsFrom(args) {
  const inputs = [];
  let copies = [1, 2, 3];
  for (let a = 0; a < args.length; a++) {
    if (args[a] === '--copies') copies = args[++a].split(',').map(Number);
    else if (args[a] === '--legal') {
      const [K, V] = args[++a].split(',').map(Number);
      const rec = s => { if (s.length >= 2) inputs.push(s.slice()); if (s.length === K) return; for (let v = 1; v <= V; v++) { s.push(v); rec(s); s.pop(); } };
      rec([1]);
    } else if (args[a] === '--random') {
      let [count, maxLen, maxVal, seed] = args[++a].split(',').map(Number);
      const rnd = () => { seed = (seed + 0x6D2B79F5) | 0; let t = seed; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
      for (let t = 0; t < count; t++) { const len = 2 + Math.floor(rnd() * (maxLen - 1)), s = [1]; while (s.length < len) s.push(1 + Math.floor(rnd() * maxVal)); inputs.push(s); }
    } else if (args[a] === '--seq') inputs.push(args[++a].split(',').map(Number));
    else for (const s of JSON.parse(fs.readFileSync(args[a], 'utf8'))) inputs.push(s);
  }
  return {inputs, copies};
}
module.exports = {O, coef, height, slot, rkey, refRow, ascends, expandTree, copyColumn, inputsFrom};
