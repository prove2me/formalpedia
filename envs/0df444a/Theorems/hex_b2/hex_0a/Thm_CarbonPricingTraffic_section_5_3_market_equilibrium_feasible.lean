-- Prove2me | Theorems.hex_b2.hex_0a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_feasible
-- name    : CarbonPricingTraffic.section_5_3_market_equilibrium_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:14:47.673645+00:00
-- url     : https://prove2.me/theorems/b20a1a0a-3953-5cd4-af0a-a0dffdaaffff
-- title:
--   Market equilibria exist for every feasible budget (several classes)
-- statement:
--   Let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}\in\mathbb R$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$. Let the travel time function $\tau$ be continuous on the set $F$ of feasible flows; no potential is assumed. Let $B\in\mathbb R^J$ be a budget vector that some feasible flow respects. Then there are prices $\lambda\in\mathbb R^J_{\ge0}$ and a Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ such that for every class $j\in J$
--   $$
--   G_j(x)\le B_j\qquad\text{and}\qquad\lambda_j\,\bigl(G_j(x)-B_j\bigr)=0 .
--   $$
--
--   Theorem 3.2 states that every feasible budget is implementable for continuous travel times and constant externalities. This statement shows that the implementing prices can always be chosen complementary to the budget: every class whose budget is not exhausted has price zero. In the language of Section 5.3, a market equilibrium exists for every feasible multi-market tradable credit scheme. Neither strict feasibility nor a potential function is needed.
--
--   **Formalization Note.** Constant externalities are `Inst.constExt g0`; the budget is only assumed to be respected by some feasible flow (no sign conditions).
-- source:
--   Strengthening of Theorem 3.2 (p. 11) of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, to market equilibria (Section 5.3, pp. 33-34); proof follows the fixed-point argument of Theorem 3.2 and the LP characterization of Theorem 3.1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Market equilibria exist for every feasible budget** (strengthening of Theorem 3.2,
Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, p. 11, to market equilibria in the sense of Section 5.3, pp. 33–34, with one
credit market per externality class). Let `τ` be continuous on `F` and let the externalities be
constant. For every budget vector `B` respected by some feasible flow there are prices
`λ ∈ ℝ^J_{≥0}` and `x ∈ WE(λ)` such that `x` respects `B` and `λ_j (G_j(x) - B_j) = 0` for every
class `j`. -/
theorem section_5_3_market_equilibrium_feasible (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) price,
      N.Respects (Inst.constExt g0) B x ∧
      ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0 := by sorry

end CarbonPricingTraffic
