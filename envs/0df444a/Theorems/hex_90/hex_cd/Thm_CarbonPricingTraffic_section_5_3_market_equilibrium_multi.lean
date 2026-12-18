-- Prove2me | Theorems.hex_90.hex_cd.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_multi
-- name    : CarbonPricingTraffic.section_5_3_market_equilibrium_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:55:35.828266+00:00
-- url     : https://prove2.me/theorems/90cd2e32-d953-5a85-9084-dff98188b4d5
-- title:
--   Multi-class market equilibria for strictly feasible budgets
-- statement:
--   Let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}\in\mathbb R$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}\,x_{i,p}$. Let the travel time function $\tau$ be continuous on the set $F$ of feasible flows; no potential is assumed. Let the budget vector $B\in\mathbb R^J$ be strictly feasible: some $y\in F$ satisfies $G_j(y)<B_j$ for every $j\in J$. Write $\mathrm{WE}(\lambda)$ for the Wardrop equilibria with respect to $c^\lambda=\tau+\sum_j\lambda_j g_{\cdot,\cdot,j}$.
--
--   Then there are prices $\lambda\in\mathbb R^J_{\ge0}$ and a flow $x\in\mathrm{WE}(\lambda)$ such that for every class $j$
--   $$
--   G_j(x)\le B_j\qquad\text{and}\qquad\lambda_j\,\bigl(G_j(x)-B_j\bigr)=0 .
--   $$
--
--   This is the multi-class version of a market equilibrium of a tradable credit scheme (Section 5.3), with one credit market per externality class. It strengthens the implementability of strictly feasible budgets for constant externalities (Theorem 3.2): the implementing prices can be chosen complementary to the budget, so every class whose budget is not exhausted has price zero.
--
--   **Formalization Note.** Constant externalities are `Inst.constExt g0`, and strict feasibility is `StrictlyRespects` at a feasible flow.
-- source:
--   Multi-class generalization of the market equilibrium in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 (pp. 33-34) and strengthening of Theorem 3.2 (p. 11) for strictly feasible budgets

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Market equilibria for several externality classes** (multi-class generalization of the
market equilibrium of a tradable credit scheme, Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34, and of Theorem 3.2,
p. 11). Let `τ` be continuous on `F`, let the externalities be constant, `g_{i,p,j} = g0 j (i,p)`,
and let the budget vector `B` be strictly feasible (some feasible `y` has `G_j(y) < B_j` for all
`j`). Then there are prices `λ ∈ ℝ^J_{≥0}` and `x ∈ WE(λ)` such that `x` respects `B` and
complementary slackness `λ_j · (G_j(x) - B_j) = 0` holds for every class `j`. -/
theorem section_5_3_market_equilibrium_multi (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects (Inst.constExt g0) B y) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) price,
      N.Respects (Inst.constExt g0) B x ∧
      ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0 := by sorry

end CarbonPricingTraffic
