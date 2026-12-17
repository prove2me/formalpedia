-- Prove2me | Theorems.hex_65.hex_66.Thm_CarbonPricingTraffic_theorem_3_4
-- name    : CarbonPricingTraffic.theorem_3_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:26:16.109639+00:00
-- url     : https://prove2.me/theorems/65669547-f331-5407-9366-4db9e86aa4d1
-- title:
--   Theorem 3.4 — smooth externalities: the scaled budget (α_j/(1−β_j)·B_j) is implementable, with explicit price bounds
-- statement:
--   Assume $\tau$ and every $g_j$ are continuous on $F$ and every $g_j$ is $(\alpha_j,\beta_j)$-smooth. Then (1) for every strictly feasible $B$ the budget $B'=(\tfrac{\alpha_j}{1-\beta_j}B_j)_j$ is implementable, and (2) for every budget vector $B$ and every $y\in F$ strictly respecting $B$ there are prices $\lambda\in\mathbb R^J_{\ge0}$ and $x\in\mathrm{WE}(\lambda)$ respecting $B'$ with $\lambda_j\le D/(\alpha_j\delta_j)$ for all $j$, where $D=\max_{x\in F}\langle\tau(x),y-x\rangle$ and $\delta_j=B_j-G_j(y)>0$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - reading: prices λ implementing B' → λ ≥ 0 and some x ∈ WE(λ) respects B'; reason: Definition 2.2.3 with the price made explicit
--   - encoding: D = max_{x∈F} ⟨τ(x), y − x⟩ → maxGap N τ y (real sSup of the image of F); reason: the maximum exists for τ continuous on the compact nonempty F, so sSup is that maximum
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.4, p. 15

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Theorem 3.4** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Theorem 3.4, p. 15). Assume `τ` and `g` are continuous and every
`g_j` is `(α_j, β_j)`-smooth. Then for any strictly feasible budget `B`, the budget
`B' = (α_j/(1−β_j) · B_j)_j` is implementable. More specifically, if `y` is a flow strictly
respecting `B`, there are prices `λ ∈ ℝ^J_{≥0}` implementing `B'` with `λ_j ≤ D/(α_j δ_j)`, where
`D = max_{x ∈ F} ⟨τ(x), y − x⟩` and `δ_j = B_j − G_j(y) > 0`.

**Formalization Note.** Continuity is on `F`. Smoothness (`IsSmooth`, Definition 3.1) includes
`g_j(F) ⊆ ℝ^P_{≥0}`, `α_j > 0`, `β_j ∈ [0,1)`; "there are `α_j, β_j`" is expressed by quantifying
over the given `α, β`. "Prices `λ` implementing `B'`": some `x ∈ WE(λ)` respects `B'`. `D` is
`maxGap N τ y` (a maximum: `τ` is continuous on the compact `F`). In the second clause `B` is a
budget vector (`B ≥ 0`) and `y ∈ F` strictly respects it. -/
theorem theorem_3_4 (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (hg : ∀ j, ContinuousOn (g j) N.feasible) (α β : J → ℝ)
    (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j)) :
    (∀ B : J → ℝ, N.StrictlyFeasible g B →
        N.BudgetImplementable τ g (fun j => α j / (1 - β j) * B j)) ∧
    ∀ (B : J → ℝ) (y : N.Flow), (∀ j, 0 ≤ B j) → y ∈ N.feasible → N.StrictlyRespects g B y →
      ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧
        (∃ x ∈ N.WE τ g price, N.Respects g (fun j => α j / (1 - β j) * B j) x) ∧
        ∀ j, price j ≤ maxGap N τ y / (α j * (B j - Inst.totalExt g j y)) := by sorry

end CarbonPricingTraffic
