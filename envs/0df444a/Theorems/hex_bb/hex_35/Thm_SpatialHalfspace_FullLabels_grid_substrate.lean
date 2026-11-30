-- Prove2me | Theorems.hex_bb.hex_35.Thm_SpatialHalfspace_FullLabels_grid_substrate
-- name    : SpatialHalfspace.FullLabels.grid_substrate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:21.204836+00:00
-- url     : https://prove2.me/theorems/bb35da95-c273-57a5-817d-9455ed314339
-- title:
--   Grid star substrate with total length $O(n^{1+1/p})$
-- statement:
--   This is the placement used in the proof of Theorem 5.1 of the source: "with the terminals placed on a unit grid of side length $\lceil n^{1/p}\rceil$ ... the total root-to-terminal distance is $O(n^{1+1/p})$".
--
--   For every $p\ge1$ there is a constant $C_g>0$ such that every finite terminal set $U$ with $n=|U|$ admits a $p$-dimensional substrate (Definition 2.1) in which the root $r_\star$ is an auxiliary vertex (not a terminal) adjacent to every terminal, and whose total link length satisfies
--   $$\sum_{f\in E_G}\ell_f\;\le\;C_g\,n^{1+1/p}.$$
--
--   The terminals sit at distinct points of the integer grid $\{0,\dots,\lceil n^{1/p}\rceil-1\}^p$, which are unit-separated, and the root is joined to each of them by a single link.
-- source:
--   V. Yang, Spatial Communication Complexity of Agnostic Halfspace Learning, STOC 2027 submission #119, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/119.pdf, p. 12 (proof sketch of Theorem 5.1) and p. 17 (App. B.3)

import Definitions.hex_ae.hex_72.Def_SpatialHalfspace_FullLabels_Substrate

namespace SpatialHalfspace.FullLabels

/-- Grid star substrate (proof of Theorem 5.1, p. 12 and App. B, p. 16). For every `p ≥ 1` there
is a constant `C_g > 0` such that every finite terminal set `U` with `n = |U|` admits a
`p`-dimensional substrate in which the root is an auxiliary (nonterminal) vertex adjacent to
every terminal, and the total link length is at most `C_g n^{1+1/p}` (terminals on the unit grid
`{0, …, ⌈n^{1/p}⌉ − 1}^p`). -/
theorem grid_substrate (p : ℕ) (hp : 1 ≤ p) : ∃ Cg : ℝ, 0 < Cg ∧ ∀ (U : Type) [Fintype U],
    ∃ S : Substrate p U, (∀ u, S.ι u ≠ S.root) ∧ (∀ u, S.graph.Adj (S.ι u) S.root) ∧
      ∑ e, S.edgeLength e ≤ Cg * (Fintype.card U : ℝ) ^ (1 + 1 / (p : ℝ)) := by sorry

end SpatialHalfspace.FullLabels
