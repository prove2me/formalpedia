-- Prove2me | Theorems.hex_8e.hex_4b.Thm_CarbonPricingTraffic_theorem_3_2
-- name    : CarbonPricingTraffic.theorem_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:37.958218+00:00
-- url     : https://prove2.me/theorems/8e4b9f00-49a4-59f5-a908-5e6779f18d22
-- title:
--   Theorem 3.2 — every feasible budget vector is implementable (continuous τ, constant g)
-- statement:
--   Let $\tau$ be continuous on $F$ and let all externality functions be constant, $g_{i,p,j}(x)=g^0_{j}(i,p)$, for a finite set $J$ of externality classes. Then every feasible budget vector $B\in\mathbb R^J_{\ge0}$ is implementable: there are prices $\lambda\in\mathbb R^J_{\ge0}$ and a Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ of $c^\lambda=\tau+\sum_j\lambda_jg_j$ with $G_j(x)\le B_j$ for every $j\in J$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - generalization: constant externality factors g_{i,p,j} ≥ 0 (Section 2's model) → constant factors g0 j (i,p) of any sign; reason: Section 3 writes g : F → ℝ; the claim holds for any sign (replace B by a Pareto-minimal point B'' ≤ B of G(F) + ℝ^J_{≥0}, which exists by compactness, and run the paper's fixed-point argument for B''), and it specializes to g ≥ 0
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.2, p. 11

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Theorem 3.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Theorem 3.2, p. 11). For continuous `τ` and constant `g`, every
feasible budget vector `B` is implementable: there are prices `λ ∈ ℝ^J_{≥0}` and a Wardrop
equilibrium `x ∈ WE(λ)` of `c^λ = τ + ∑_j λ_j g_j` with `G_j(x) ≤ B_j` for every `j ∈ J`.

**Formalization Note.** `τ` is continuous on `F`; the constant externality factors
`g0 j (i,p) = g_{i,p,j}` are arbitrary reals (Section 3 writes `g : F → ℝ`; Section 2's model has
`g ≥ 0`, so allowing any sign is a declared generalization). `J` is any finite set; `B` is any
feasible budget vector in `ℝ^J_{≥0}`. Paths are abstract finite nonempty sets per commodity. -/
theorem theorem_3_2 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : N.BudgetFeasible (Inst.constExt g0) B) :
    N.BudgetImplementable τ (Inst.constExt g0) B := by sorry

end CarbonPricingTraffic
