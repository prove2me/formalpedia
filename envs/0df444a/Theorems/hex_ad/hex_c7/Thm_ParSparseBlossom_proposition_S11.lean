-- Prove2me | Theorems.hex_ad.hex_c7.Thm_ParSparseBlossom_proposition_S11
-- name    : ParSparseBlossom.proposition_S11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:32.38853+00:00
-- url     : https://prove2.me/theorems/adc72cd7-8d0c-58bf-81b2-de203f169f03
-- title:
--   Proposition S11 — distinct $(d,b)_E$-clusters in the same set are disjoint when $b\ge d$
-- statement:
--   Let $G$ be a weighted graph and $N\subseteq E$. If $C$ and $C'$ are $(d,b)_E$-clusters in $N$ with $b\ge d$ and $C\ne C'$, then $C\cap C'=\emptyset$.
--
--   Differences from the source:
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Proposition S11, p. 22

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Proposition S11 (arXiv:2609.12262v1, p. 22), separation of edge-induced clusters: if `C`,
`C'` are `(d, b)_E`-clusters in the same set `N` with `b ≥ d` and `C ≠ C'`, then `C ∩ C' = ∅`. -/
theorem proposition_S11 {V : Type*} (W : WGraph V) (N C C' : Set W.G.edgeSet) (d b : ℝ)
    (hdb : d ≤ b) (hC : W.EIsCluster N d b C) (hC' : W.EIsCluster N d b C') (hne : C ≠ C') :
    Disjoint C C' := by sorry

end ParSparseBlossom
