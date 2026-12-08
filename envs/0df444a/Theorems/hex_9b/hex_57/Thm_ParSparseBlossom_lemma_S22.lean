-- Prove2me | Theorems.hex_9b.hex_57.Thm_ParSparseBlossom_lemma_S22
-- name    : ParSparseBlossom.lemma_S22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:36.582957+00:00
-- url     : https://prove2.me/theorems/9b577865-50ba-50c7-b6a1-7b5fad7ec0c5
-- title:
--   Lemma S22 — extended SB clusters stop before merging; $m^E_k\le(d^E_k+w_{\max})/\varphi_k$
-- statement:
--   Run global sparse blossom on the detection events $D$ of a faulty-edge set $N$ (finite graph, even positive integer weights, any tie-breaking rule). Level-$k$ error clusters are the $(d^E_k,b^E_k)_E$-clusters of $N_k$, with (S47). Let $\varphi_k$ be defined by (S123) and assume, for all $k\ge1$,
--   $$\varphi_k>2\,\frac{d^E_k+w_{\max}}{b^E_k-w_{\max}}>0\quad\text{(S124)}.$$
--   Then (1) any level-$k$ extended SB cluster stops growing (is stable) before it merges with any distinct level-$k'$ extended SB cluster with $k'\ge k$; (2) $m^E_k\le(d^E_k+w_{\max})/\varphi_k$.
--
--   Differences from the source:
--   - reading: "stops growing before merging with any level-k' extended SB cluster with k' ≥ k" → if a level-k class and a distinct level-k' class (k' ≥ k) are joined at time t + 1, the level-k class is stable (all its SB clusters valid) at time t; reason: formal reading of "stops before merging"
--   - reading: margin: the maximum distance from the boundary of the highest-level cluster inside C̃_t to the boundary of C̃_t (Definitions S21, S25) → m(C̃_t) ≤ m: every vertex and every mono-edge of the class lies within d_V-distance m (to its far end, for a mono-edge) of a vertex of a highest-level cluster contained in the class; reason: pins "boundary" and "distance" in the definition
--   - reading: sparse blossom of Ref. [20], described informally in Sec. S1 (graph-fill regions, events (a)-(g), δ = 1) → the event-driven blossom dynamics of ParSparseBlossom.SparseBlossom: regions collide when d_V(u, v) ≤ cover(u) + cover(v), boundary hits when d_V(u, V_bd) ≤ cover(u), events (a)-(g) processed one at a time at each integer time, then outer radii +1 and inner radii −1, stop when no alternating tree remains; reason: the paper prints no formal model; this is the primal-dual model of Sec. S1 with uniform dual update δ = 1 and regions represented by their radii
--   - reading: simultaneous events are processed by the implementation in an unspecified order → every tie-breaking rule given by an injective ranking ρ of event keys (a detector pair, a detector and the boundary, an imploding node); at each time the enabled event of least rank is processed; reason: the source does not fix the order; the statement is required for every rule that depends only on the objects an event involves; rules that depend on the global history of a priority queue are not covered
--   - reading: edge weights scaled to even integers so that all sparse-blossom events occur at integer times (p. 4, Sec. S1), a standing convention not repeated in the statement → hypothesis EvenWeights (every weight is 2m, m ≥ 1 a natural number); reason: the standing convention of the paper for every sparse-blossom statement (Definition S17 relies on it)
--   - reading: SB clusters (Definition S18): singletons merged on a COLLIDE event between regions of different SB clusters with one region growing; highlighted mono-edges → SB clusters as classes of detectors joined by processed collision events, with the vertices and mono-edges explored by their regions up to time t; reason: pins the merge rule and the explored region in the dynamics model; a collision event always involves a growing (outer) region
--   - reading: extended SB clusters as classes on mono-edges (Definition S20) → classes on vertices and mono-edges; a level-k error cluster contributes its endpoints and its mono-edges; reason: an extended SB cluster generated at t = 0 by an error cluster contains its active detectors (Fig. 2, p. 4), which have no mono-edge yet
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S22, p. 28

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S22 (arXiv:2609.12262v1, p. 28), stopping guarantee on the growth of extended SB
clusters: for global
sparse blossom on the detection events `D(N)` of a faulty-edge set `N` (finite graph, even positive
integer weights, any tie-breaking rule), with level-`k` error clusters the `(d^E_k, b^E_k)_E`-clusters
of `N` (scales with (S47)), `φ_k` of (S123) and `φ_k > 2(d^E_k + w_max)/(b^E_k - w_max) > 0` for all
`k` (S124): (1) any level-`k` extended SB cluster stops
growing (is stable) before merging with any distinct level-`k'` extended SB cluster with `k' ≥ k`;
(2) `m^E_k ≤ (d^E_k + w_max)/φ_k` (S125). -/
theorem lemma_S22 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (hev : W.EvenWeights) (dE bE : ℕ → ℝ) (hsc : ScaleSeq dE bE)
    (hcond : CondS22 W.wmax dE bE) (N : Set W.G.edgeSet) (ρ : EvKey V → ℕ) (hρ : IsTieRule ρ) :
    W.StopsBeforeMerge ρ (fresh (W.syndrome N)) (W.errLevelCl dE bE N) ∧
    W.MarginBound ρ (fresh (W.syndrome N)) (W.errLevelCl dE bE N)
      (fun k => (dE k + W.wmax) / phiE W.wmax dE bE k) := by sorry

end ParSparseBlossom
