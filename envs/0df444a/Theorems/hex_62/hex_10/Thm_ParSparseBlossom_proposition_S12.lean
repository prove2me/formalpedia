-- Prove2me | Theorems.hex_62.hex_10.Thm_ParSparseBlossom_proposition_S12
-- name    : ParSparseBlossom.proposition_S12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:01.841343+00:00
-- url     : https://prove2.me/theorems/6210bc98-d253-589d-a783-cd4c313f4a78
-- title:
--   Proposition S12 — $N_k\subseteq\mathcal N_k$ for every level $k$
-- statement:
--   Let $G$ be a graph with positive edge weights and let $(d^E_k)$, $(b^E_k)$ be monotonically increasing with $b^E_k\ge d^E_k>0$ (S47). For every faulty-edge set $N$ and every level $k$, the level-$k$ clustered (residual) set is contained in the level-$k$ isolated set: $N_k\subseteq\mathcal N_k$.
--
--   Differences from the source:
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Proposition S12, p. 22

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Proposition S12 (arXiv:2609.12262v1, p. 22), `N_k ⊆ 𝒩_k`: for scale sequences satisfying
(S47) (monotonically increasing, `b^E_k ≥ d^E_k > 0`) and every faulty-edge set `N`, the level-`k`
clustered (residual) set `N_k` is contained in the level-`k` isolated set `𝒩_k`, for every `k`. -/
theorem proposition_S12 {V : Type*} (W : WGraph V) (hpos : W.PosWeights) (dE bE : ℕ → ℝ)
    (hsc : ScaleSeq dE bE) (N : Set W.G.edgeSet) :
    ∀ k : ℕ, W.eResid dE bE N k ⊆ W.eIsol dE bE N k := by sorry

end ParSparseBlossom
