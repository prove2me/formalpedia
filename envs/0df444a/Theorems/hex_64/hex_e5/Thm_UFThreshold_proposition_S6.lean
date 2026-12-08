-- Prove2me | Theorems.hex_64.hex_e5.Thm_UFThreshold_proposition_S6
-- name    : UFThreshold.proposition_S6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:49.08211+00:00
-- url     : https://prove2.me/theorems/64e5bdec-320e-525a-8e6c-f5b0a9f4ffc9
-- title:
--   Proposition S6 — distinct $(D,B)$-clusters are disjoint when $B\ge D$
-- statement:
--   Let $G=(V,E)$ be a graph, $N\subseteq E$, and let $C$ and $C'$ be $(D,B)$-clusters in $N$. If $B\ge D$ and $C\ne C'$, then
--
--   $$
--   C\cap C'=\emptyset.
--   $$
--
--   Hence the level-$k$ clustered set $E_k$ splits into disjoint $(d_k,b_k)$-clusters, the level-$k$ clusters of the error configuration.
--
--   Differences from the source:
--   - encoding: edge distance in the line graph, min over pairs → line-graph distance in ℕ∞ (+∞ between components); dist(C,C') > B as 'every pair farther than B' (+∞ for an empty set); reason: Lean convention; same values whenever the paper's distances are defined
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Proposition S6, p. 18

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering

namespace UFThreshold

/-- Proposition S6 (arXiv:2602.20238v2, p. 18): two distinct `(D, B)`-clusters in the same edge
set `N` are disjoint when `B ≥ D`. -/
theorem proposition_S6 {V : Type*} (G : SimpleGraph V) (N : Set G.edgeSet) (D B : ℝ)
    (C C' : Set G.edgeSet) (hC : IsClusterIn G N D B C) (hC' : IsClusterIn G N D B C')
    (hBD : D ≤ B) (hne : C ≠ C') : Disjoint C C' := by sorry

end UFThreshold
