// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, implemented from
// scratch in plain JavaScript (erasable TypeScript: no type syntax at all).
//
// Phase 1 drives the cube into the subgroup G1 = <U, D, R2, F2, L2, B2> (all
// corners/edges oriented, middle-slice edges in the slice), tracked with the
// coordinates twist (2187), flip (2048) and slice (495) and the combined
// pruning tables sliceFlip / sliceTwist. Phase 2 solves inside G1 with the
// coordinates corner permutation (40320), UD-edge permutation (40320) and
// middle-edge permutation (24) and the combined pruning tables cpMp / epMp.
// The search enumerates phase-1 prefixes by increasing depth and, for each,
// the shortest phase-2 suffix, keeping the best total found within a fixed
// node budget (deterministic: nodes are counted, the clock is never read).
//
// Cube model (faces U R F D L B; corners URF UFL ULB UBR DFR DLF DBL DRB;
// edges UR UF UL UB DR DF DL DB FR FL BL BR) follows the competition's
// cube specification: a move is face*3 + power (0 quarter, 1 half, 2 prime).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ constants

const FACES = 'URFDLB';
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 495;
const N_CP = 40320;
const N_EP = 40320;
const N_MP = 24;

// The six basic face turns: for each, cp[i]/ep[i] is the position whose cubie
// moves to position i, co[i]/eo[i] the orientation it gains there.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Phase 2 moves: U U2 U' R2 F2 D D2 D' L2 B2 (move numbers in the 18-move set).
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

// Next moves after a move of face `last` (6 = none): never the same face
// twice running; opposite faces only in the order U D, R L, F B (the other
// order commutes with it, so it is the same sequence twice).
function nextMoves(moves) {
  const out = [];
  for (let last = 0; last < 7; last++) {
    const list = [];
    for (const m of moves) {
      const f = (m / 3) | 0;
      if (last === 6 || (f !== last && f !== last - 3)) list.push(m);
    }
    out.push(list);
  }
  return out;
}
const ALL18 = Array.from({ length: 18 }, (_, m) => m);
const NEXT1 = nextMoves(ALL18);
const NEXT2 = nextMoves(MOVES2).map((list) => list.map((m) => MOVES2.indexOf(m)));

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = (() => {
  const t = Array.from({ length: 13 }, () => new Array(13).fill(0));
  for (let n = 0; n <= 12; n++) {
    t[n][0] = 1;
    for (let k = 1; k <= n; k++) t[n][k] = t[n - 1][k - 1] + t[n - 1][k];
  }
  return t;
})();

// ------------------------------------------------------------------ cube state

// A cubie cube as four plain arrays. `parse` reads a 54-letter facelet string.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function parseFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2,
    );
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// Apply move m (face*3+power) to a cubie cube in place, via scratch buffers.
const _cp = new Int8Array(8);
const _co = new Int8Array(8);
const _ep = new Int8Array(12);
const _eo = new Int8Array(12);
function applyMove(cube, m) {
  const face = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) {
    const b = BASIC[face];
    const { cp, co, ep, eo } = cube;
    for (let i = 0; i < 8; i++) {
      _cp[i] = cp[b.cp[i]];
      _co[i] = (co[b.cp[i]] + b.co[i]) % 3;
    }
    for (let i = 0; i < 12; i++) {
      _ep[i] = ep[b.ep[i]];
      _eo[i] = (eo[b.ep[i]] + b.eo[i]) % 2;
    }
    for (let i = 0; i < 8; i++) { cp[i] = _cp[i]; co[i] = _co[i]; }
    for (let i = 0; i < 12; i++) { ep[i] = _ep[i]; eo[i] = _eo[i]; }
  }
}

// ------------------------------------------------------------------ coordinates

function twistGet(co) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + co[i];
  return v;
}
function twistSet(cube, t) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) {
    cube.co[i] = t % 3;
    sum += cube.co[i];
    t = (t / 3) | 0;
  }
  cube.co[7] = (3 - (sum % 3)) % 3;
}
function flipGet(eo) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + eo[i];
  return v;
}
function flipSet(cube, f) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) {
    cube.eo[i] = f % 2;
    sum += cube.eo[i];
    f = (f / 2) | 0;
  }
  cube.eo[11] = (2 - (sum % 2)) % 2;
}
// Slice: combination index of the positions of the four middle edges
// (FR FL BL BR, edges 8..11) among the twelve edge positions, counted from
// the end so the solved cube (middle edges in the last four positions) is 0.
function sliceGet(ep) {
  let v = 0;
  let x = 0;
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) {
      v += CNK[i][x + 1];
      x++;
    }
  }
  return 494 - v;
}
function sliceSet(cube, c) {
  let s = 494 - c;
  const pos = new Array(4);
  let x = 3;
  for (let p = 11; p >= 0 && x >= 0; p--) {
    if (s >= CNK[p][x + 1]) {
      pos[x] = p;
      s -= CNK[p][x + 1];
      x--;
    }
  }
  const ep = cube.ep;
  let a = 0;
  let b = 8;
  for (let i = 0; i < 12; i++) ep[i] = pos.includes(i) ? b++ : a++;
}
// Lehmer-code permutation coordinates.
function permGet(p, n) {
  let v = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    v += c * FACT[n - 1 - i];
  }
  return v;
}
function permSet(p, n, v) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (v / f) | 0;
    v %= f;
    p[i] = avail.splice(d, 1)[0];
  }
}
const cpGet = (cube) => permGet(cube.cp, 8);
function cpSet(cube, v) {
  permSet(cube.cp, 8, v);
}
const ep8Get = (cube) => permGet(cube.ep, 8);
function ep8Set(cube, v) {
  permSet(cube.ep, 8, v);
  for (let i = 8; i < 12; i++) cube.ep[i] = i;
}
function mpGet(cube) {
  const p = [cube.ep[8] - 8, cube.ep[9] - 8, cube.ep[10] - 8, cube.ep[11] - 8];
  return permGet(p, 4);
}
function mpSet(cube, v) {
  const p = [0, 1, 2, 3];
  permSet(p, 4, v);
  for (let i = 0; i < 8; i++) cube.ep[i] = i;
  for (let i = 0; i < 4; i++) cube.ep[8 + i] = 8 + p[i];
}

// ------------------------------------------------------------------ tables

const T = {};
function freshCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

// Move table: table[i * nMoves + mi] = coordinate after move moves[mi].
function buildMoveTable(size, moves, set, get) {
  const nMoves = moves.length;
  const table = new Int32Array(size * nMoves);
  const cube = freshCube();
  for (let i = 0; i < size; i++) {
    // Reset to solved, then set only this coordinate.
    cube.cp = [0, 1, 2, 3, 4, 5, 6, 7];
    cube.co = [0, 0, 0, 0, 0, 0, 0, 0];
    cube.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    cube.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    set(cube, i);
    for (let mi = 0; mi < nMoves; mi++) {
      applyMove(cube, moves[mi]);
      table[i * nMoves + mi] = get(cube);
      // Undo the move by applying its inverse (power 0<->2, 1 stays).
      const m = moves[mi];
      const inv = (m % 3) === 1 ? m : (m / 3 | 0) * 3 + (2 - (m % 3));
      applyMove(cube, inv);
    }
  }
  return table;
}

// Breadth-first pruning table over a combined coordinate.
// next(state, mi) returns the successor state; size is the state count.
function buildPruning(size, nMoves, next) {
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  dist[0] = 0;
  q[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    for (let mi = 0; mi < nMoves; mi++) {
      const t = next(s, mi);
      if (dist[t] === 255) {
        dist[t] = d;
        q[tail++] = t;
      }
    }
  }
  return dist;
}

function initTables() {
  if (T.ready) return;
  T.twist = buildMoveTable(N_TWIST, ALL18, (c, v) => twistSet(c, v), (c) => twistGet(c.co));
  T.flip = buildMoveTable(N_FLIP, ALL18, (c, v) => flipSet(c, v), (c) => flipGet(c.eo));
  T.slice = buildMoveTable(N_SLICE, ALL18, (c, v) => sliceSet(c, v), (c) => sliceGet(c.ep));
  T.cp = buildMoveTable(N_CP, MOVES2, (c, v) => cpSet(c, v), (c) => cpGet(c));
  T.ep = buildMoveTable(N_EP, MOVES2, (c, v) => ep8Set(c, v), (c) => ep8Get(c));
  T.mp = buildMoveTable(N_MP, MOVES2, (c, v) => mpSet(c, v), (c) => mpGet(c));

  const { twist, flip, slice, cp, ep, mp } = T;
  T.sliceFlip = buildPruning(N_FLIP * N_SLICE, 18, (s, m) => {
    const f = (s / N_SLICE) | 0;
    const sl = s % N_SLICE;
    return flip[f * 18 + m] * N_SLICE + slice[sl * 18 + m];
  });
  T.sliceTwist = buildPruning(N_TWIST * N_SLICE, 18, (s, m) => {
    const t = (s / N_SLICE) | 0;
    const sl = s % N_SLICE;
    return twist[t * 18 + m] * N_SLICE + slice[sl * 18 + m];
  });
  T.cpMp = buildPruning(N_CP * N_MP, 10, (s, mi) => {
    const c = (s / N_MP) | 0;
    const mpv = s % N_MP;
    return cp[c * 10 + mi] * N_MP + mp[mpv * 10 + mi];
  });
  T.epMp = buildPruning(N_EP * N_MP, 10, (s, mi) => {
    const e = (s / N_MP) | 0;
    const mpv = s % N_MP;
    return ep[e * 10 + mi] * N_MP + mp[mpv * 10 + mi];
  });
  T.ready = true;
}

// ------------------------------------------------------------------ rotations
// The two-phase subgroup depends on which axis is U/D. Three distinct axes
// exist; solving the cube rotated so another axis is U/D and mapping the
// moves back often finds a shorter solution. A rotation is a permutation of
// the 54 facelets plus a relabelling of the letters (a sticker of old centre
// L now belongs to the centre at rho(L)); the move back-map is rho^-1.
//   X: top -> front (U->F, F->D, D->B, B->U, R->R, L->L)
//   Z: right -> top (U->L, R->U, D->R, L->D, F->F, B->B)
function buildRot(rules, relabel, backMap) {
  const perm = new Array(54);
  for (let nf = 0; nf < 6; nf++) {
    const [of_, fn] = rules[nf];
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const [or_, oc] = fn(r, c);
        perm[nf * 9 + r * 3 + c] = of_ * 9 + or_ * 3 + oc;
      }
    }
  }
  return { perm, relabel, backMap };
}
const ROT_X = buildRot(
  [
    [5, (r, c) => [2 - r, 2 - c]],
    [1, (r, c) => [c, 2 - r]],
    [0, (r, c) => [r, c]],
    [2, (r, c) => [r, c]],
    [4, (r, c) => [2 - c, r]],
    [3, (r, c) => [2 - r, 2 - c]],
  ],
  [2, 1, 3, 5, 4, 0],
  [5, 1, 0, 2, 4, 3],
);
const ROT_Z = buildRot(
  [
    [1, (r, c) => [c, 2 - r]],
    [3, (r, c) => [c, 2 - r]],
    [2, (r, c) => [c, 2 - r]],
    [4, (r, c) => [c, 2 - r]],
    [0, (r, c) => [c, 2 - r]],
    [5, (r, c) => [2 - c, r]],
  ],
  [4, 0, 2, 1, 3, 5],
  [1, 3, 2, 4, 0, 5],
);
function rotateFacelets(s, rot) {
  let out = '';
  for (let i = 0; i < 54; i++) {
    out += FACES[rot.relabel[FACES.indexOf(s[rot.perm[i]])]];
  }
  return out;
}

// ------------------------------------------------------------------ search

// Node budgets per cube. The whole set is 10 cubes; tables take a few seconds
// and the search dominates, so this keeps the run well inside the 60 s wall
// on one CPU while still finding short solutions.
const NODES_ORIENTATION_0 = 20000000;
const NODES_OTHER_ORIENTATION = 10000000;

function solveCube(cube, nodeBudget, maxLen = 23, allowFallback = true) {
  const flip0 = flipGet(cube.eo);
  const twist0 = twistGet(cube.co);
  const slice0 = sliceGet(cube.ep);
  const { twist, flip, slice, cp, ep, mp, sliceFlip, sliceTwist, cpMp, epMp } = T;

  const dist1 = (f, t, s) => {
    const a = sliceFlip[f * N_SLICE + s];
    const b = sliceTwist[t * N_SLICE + s];
    return a > b ? a : b;
  };
  const dist2 = (c, e, m) => {
    const a = cpMp[c * N_MP + m];
    const b = epMp[e * N_MP + m];
    return a > b ? a : b;
  };

  const path = new Int8Array(40);
  let best = null;
  let bestLen = maxLen; // accept solutions shorter than maxLen
  let spent = 0;
  let stop = false;

  function phase2(depth, togo, c, e, m, last) {
    if (++spent > nodeBudget) {
      stop = true;
      return false;
    }
    if (dist2(c, e, m) > togo) return false;
    if (togo === 0) return true;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const mi = next[k];
      path[depth] = MOVES2[mi];
      if (phase2(depth + 1, togo - 1, cp[c * 10 + mi], ep[e * 10 + mi], mp[m * 10 + mi], (MOVES2[mi] / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    // Replay the phase-1 path on the input cube to get the phase-2 coordinates.
    const c2 = {
      cp: cube.cp.slice(),
      co: cube.co.slice(),
      ep: cube.ep.slice(),
      eo: cube.eo.slice(),
    };
    for (let i = 0; i < d1; i++) applyMove(c2, path[i]);
    const c = cpGet(c2);
    const e = ep8Get(c2);
    const m = mpGet(c2);
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(c, e, m);
    if (d1 + d2min >= bestLen) return;
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, c, e, m, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, f, t, s, last) {
    if (++spent > nodeBudget) {
      stop = true;
      return;
    }
    if (togo === 0) {
      if (dist1(f, t, s) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(f, t, s) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const mv = next[k];
      path[depth] = mv;
      phase1(depth + 1, togo - 1, flip[f * 18 + mv], twist[t * 18 + mv], slice[s * 18 + mv], (mv / 3) | 0);
      if (stop) return;
    }
  }

  // Phase 1 by increasing depth (at most 12: every cube reaches G1 in <= 12).
  for (let d1 = 0; d1 <= 12 && d1 < bestLen && !stop; d1++) {
    phase1(0, d1, flip0, twist0, slice0, 6);
  }

  if (best !== null) return best;
  if (!allowFallback) return null;

  // Fallback: a longer search (up to 30 moves) with a fresh node allowance,
  // so a cube is never left unanswered for lack of search.
  bestLen = 31;
  spent = 0;
  stop = false;
  for (let d1 = 0; d1 <= 12 && d1 < bestLen && !stop; d1++) {
    phase1(0, d1, flip0, twist0, slice0, 6);
  }
  return best;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ------------------------------------------------------------------ driver

function main() {
  initTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const s = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    let moves = null;
    const cube0 = parseFacelets(s);
    if (cube0 !== null) {
      moves = solveCube(cube0, NODES_ORIENTATION_0, 23, true);
      // The other two axes: only a strictly shorter solution counts.
      for (const rot of [ROT_X, ROT_Z]) {
        if (moves === null) break;
        const cube = parseFacelets(rotateFacelets(s, rot));
        if (cube === null) continue;
        const sol = solveCube(cube, NODES_OTHER_ORIENTATION, moves.length, false);
        if (sol !== null && sol.length < moves.length) {
          moves = sol.map((m) => rot.backMap[(m / 3) | 0] * 3 + (m % 3));
        }
      }
    }
    if (moves === null) moves = [];
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}

main();
