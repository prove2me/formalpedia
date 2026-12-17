-- Prove2me | Theorems.hex_87.hex_fb.Thm_CarbonPricingTraffic_theorem_3_1
-- name    : CarbonPricingTraffic.theorem_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:28.191659+00:00
-- url     : https://prove2.me/theorems/87fb0916-aabb-5a49-bacd-a296458cfff4
-- title:
--   Theorem 3.1 — a flow is implementable iff it solves LP (1)
-- statement:
--   For arbitrary travel time and externality functions on $F$ (no continuity, any sign) and any finite $J$, a flow $u\in F$ is implementable (in $\mathrm{WE}(\lambda)$ for some $\lambda\in\mathbb R^J_{\ge0}$) if and only if $u$ is an optimal solution of the linear program
--   $$\min_{x\in F}\sum_{(i,p)}\tau_{i,p}(u)\,x_{i,p}\quad\text{s.t.}\quad\sum_{(i,p)}g_{i,p,j}(u)\,x_{i,p}\le G_j(u)\ \ (j\in J).\qquad(1)$$
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - reading: u solves the linear program (1) → SolvesLP1: u ∈ F is an optimal solution of (1); reason: u is always feasible for (1), so 'solves' means optimal
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Theorem 3.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Theorem 3.1, p. 10). A flow `u ∈ F` is implementable if and only if
it solves the linear program (1): `min_{x ∈ F} ∑ τ_{i,p}(u) x_{i,p}` s.t.
`∑ g_{i,p,j}(u) x_{i,p} ≤ G_j(u)` for all `j ∈ J`.

**Formalization Note.** Section 3's general setting (p. 10): arbitrary travel time and externality
functions `F → ℝ` (no continuity, no sign), any finite `J`. "Solves (1)" means `u` is an optimal
solution of (1) (`SolvesLP1`). The paths are abstract finite nonempty sets per commodity. -/
theorem theorem_3_1 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (u : N.Flow) (hu : u ∈ N.feasible) :
    N.FlowImplementable τ g u ↔ N.SolvesLP1 τ g u := by sorry

end CarbonPricingTraffic
