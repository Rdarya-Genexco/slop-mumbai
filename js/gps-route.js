// GPS routing along the map's roads: a graph of every named street (GEO.roads) and every structure (flyovers, the
// Sea Link, the Coastal Road's tunnels; GEO.structures), searched with A*. One-way streets and carriageways are
// followed; if that leaves no way through (a gap in the data), the search runs again ignoring them.
import { GEO } from './mumbai-geodata.js';

const SNAP = 3; // vertices closer than this join (ways that meet share a node, give or take simplification)
const nodes = []; // [x, z]
const adj = []; // per node: [[to, length, oneway-ok-forward]]
const keyOf = (x, z) => Math.round(x / SNAP) * 1000003 + Math.round(z / SNAP);
const byKey = new Map();
const CELL = 64;
const cells = new Map(); // node index by 64 m cell, to find the nearest node to a point

function nodeAt(x, z) {
  const k = keyOf(x, z);
  let n = byKey.get(k);
  if (n !== undefined) return n;
  n = nodes.length;
  nodes.push([x, z]);
  adj.push([]);
  byKey.set(k, n);
  const ck = Math.floor(x / CELL) * 100003 + Math.floor(z / CELL);
  let l = cells.get(ck);
  if (!l) cells.set(ck, (l = []));
  l.push(n);
  return n;
}

// dir: 1 travel in point order only, -1 against it only, 0 both
function addWay(pts, dir) {
  let prev = null;
  for (const [x, z] of pts) {
    const n = nodeAt(x, z);
    if (prev !== null && prev !== n) {
      const L = Math.hypot(nodes[n][0] - nodes[prev][0], nodes[n][1] - nodes[prev][1]);
      adj[prev].push([n, L, dir >= 0]);
      adj[n].push([prev, L, dir <= 0]);
    }
    prev = n;
  }
}

let built = false;
function build() {
  if (built) return;
  built = true;
  for (const r of GEO.roads || []) {
    const f = r[5], pts = [];
    for (let i = 0; i + 1 < f.length; i += 2) pts.push([f[i], f[i + 1]]);
    addWay(pts, r[2] || 0);
  }
  for (const s of GEO.structures || []) {
    const f = s[5], pts = [];
    for (let i = 0; i + 2 < f.length; i += 3) pts.push([f[i], f[i + 1]]);
    addWay(pts, s[3] || 0);
  }
  // ways whose ends stop short of the road they meet (simplified or split in the data): join an end node to the
  // nearest other node within 12 m
  for (let n = 0; n < nodes.length; n++) {
    if (adj[n].length !== 1) continue;
    const [x, z] = nodes[n];
    let best = -1, bd = 12;
    for (let ix = Math.floor((x - 12) / CELL); ix <= Math.floor((x + 12) / CELL); ix++)
      for (let iz = Math.floor((z - 12) / CELL); iz <= Math.floor((z + 12) / CELL); iz++)
        for (const m of cells.get(ix * 100003 + iz) || []) {
          if (m === n || adj[n][0][0] === m) continue;
          const d = Math.hypot(nodes[m][0] - x, nodes[m][1] - z);
          if (d < bd) { bd = d; best = m; }
        }
    if (best >= 0) { adj[n].push([best, bd, true]); adj[best].push([n, bd, true]); }
  }
}

function nearestNode(x, z) {
  for (let r = 1; r < 40; r++) {
    let best = -1, bd = Infinity;
    const cx = Math.floor(x / CELL), cz = Math.floor(z / CELL);
    for (let ix = cx - r; ix <= cx + r; ix++)
      for (let iz = cz - r; iz <= cz + r; iz++)
        for (const n of cells.get(ix * 100003 + iz) || []) {
          if (!adj[n].length) continue;
          const d = Math.hypot(nodes[n][0] - x, nodes[n][1] - z);
          if (d < bd) { bd = d; best = n; }
        }
    if (best >= 0 && bd < r * CELL) return best;
  }
  return -1;
}

// binary heap of [f, node]
function astar(a, b, oneway) {
  const N = nodes.length;
  const g = new Float64Array(N).fill(Infinity), from = new Int32Array(N).fill(-1);
  const [bx, bz] = nodes[b];
  const heap = [];
  const push = (f, n) => {
    heap.push([f, n]);
    let i = heap.length - 1;
    while (i > 0) { const p = (i - 1) >> 1; if (heap[p][0] <= heap[i][0]) break; [heap[p], heap[i]] = [heap[i], heap[p]]; i = p; }
  };
  const pop = () => {
    const top = heap[0], last = heap.pop();
    if (heap.length) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = 2 * i + 1, r = l + 1;
        let m = i;
        if (l < heap.length && heap[l][0] < heap[m][0]) m = l;
        if (r < heap.length && heap[r][0] < heap[m][0]) m = r;
        if (m === i) break;
        [heap[m], heap[i]] = [heap[i], heap[m]];
        i = m;
      }
    }
    return top;
  };
  g[a] = 0;
  push(Math.hypot(nodes[a][0] - bx, nodes[a][1] - bz), a);
  while (heap.length) {
    const [f, n] = pop();
    if (n === b) break;
    if (f - Math.hypot(nodes[n][0] - bx, nodes[n][1] - bz) > g[n] + 1e-6) continue; // stale entry
    for (const [m, L, ok] of adj[n]) {
      if (oneway && !ok) continue;
      const ng = g[n] + L;
      if (ng < g[m]) { g[m] = ng; from[m] = n; push(ng + Math.hypot(nodes[m][0] - bx, nodes[m][1] - bz), m); }
    }
  }
  if (from[b] === -1 && a !== b) return null;
  const path = [];
  for (let n = b; n !== -1; n = from[n]) path.push(nodes[n]);
  return path.reverse();
}

/** A route from (x0, z0) to (x1, z1) along the roads: [[x, z], ...] starting and ending at the two points. */
function findRoute(x0, z0, x1, z1) {
  build();
  const a = nearestNode(x0, z0), b = nearestNode(x1, z1);
  if (a < 0 || b < 0) return [[x0, z0], [x1, z1]];
  const path = astar(a, b, true) || astar(a, b, false);
  if (!path) return [[x0, z0], [x1, z1]];
  return [[x0, z0], ...path, [x1, z1]];
}

export { findRoute };
