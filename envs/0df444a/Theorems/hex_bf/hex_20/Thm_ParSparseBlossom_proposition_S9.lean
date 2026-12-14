-- Prove2me | Theorems.hex_bf.hex_20.Thm_ParSparseBlossom_proposition_S9
-- name    : ParSparseBlossom.proposition_S9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:54.920606+00:00
-- url     : https://prove2.me/theorems/bf20c02a-e7d5-53e8-92e0-d25020810d03
-- title:
--   Proposition S9 — isolation in $N'$ implies $(2r,R-r)$-clustering in $N$
-- statement:
--   Let $G$ be a graph with positive edge weights, $N\subseteq N'\subseteq E$ and $e\in N$, and let $r\ge0$ and $R$ be reals. If $e$ is $(r,R)_E$-isolated in $N'$, then $e$ is $(2r,R-r)_E$-clustered in $N$: there is $C\subseteq N$ with $e\in C$, $\operatorname{diam}_E(C)\le2r$ and $d_{C_E}(N\setminus C,C)>R-r$.
--
--   Differences from the source:
--   - reading: radius r of the annulus B_e(R) \ B_e(r) → 0 ≤ r; reason: r is a radius (the source uses r = d^E_k/2 > 0); for r < 0 and R < 0 every edge is (r, R)-isolated but no edge is (2r, ·)-clustered, since d_E(e, e) = 0
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Proposition S9, p. 21

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Proposition S9 (arXiv:2609.12262v1, p. 21), isolation implying clustering for edges: let
`N ⊆ N' ⊆ E` and `e ∈ N`. If `e` is `(r, R)_E`-isolated in `N'` (radius `r ≥ 0`), then `e` is
`(2r, R - r)_E`-clustered in `N`. -/
theorem proposition_S9 {V : Type*} (W : WGraph V) (hpos : W.PosWeights)
    (N N' : Set W.G.edgeSet) (hNN' : N ⊆ N') (e : W.G.edgeSet) (he : e ∈ N) (r R : ℝ)
    (hr : 0 ≤ r) (hiso : W.EIsolatedIn N' r R e) :
    W.EClustered N (2 * r) (R - r) e := by sorry

end ParSparseBlossom
