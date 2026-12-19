-- Prove2me | Theorems.hex_6b.hex_0d.Thm_CarbonPricingTraffic_price_unit_rescaling_invariance
-- name    : CarbonPricingTraffic.price_unit_rescaling_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:12:04.627219+00:00
-- url     : https://prove2.me/theorems/6b0d710b-a9c4-5d30-b8b3-f6d7ccc4174b
-- title:
--   Changing the units of pollutant prices leaves Wardrop equilibria unchanged
-- statement:
--   This lemma records that the price of each pollutant can be measured in its own units without changing anything about the traffic equilibria. Rescaling the emission factors of pollutant $j$ by $s_j$ and dividing its price by $s_j$ leaves the priced costs, and hence the Wardrop equilibria, unchanged, while the total emissions of pollutant $j$ are multiplied by $s_j$.
--
--   Let $\tau$ be a cost map on flows, and let $g_j\in\mathbb R^P$ ($j\in J$) be constant emission factors with total emissions $G_j(x)=\sum_pg_{j,p}x_p$. For a price vector $\lambda\in\mathbb R^J$, write $\mathrm{WE}_g(\lambda)$ for the set of Wardrop equilibria for the priced costs
--   $$c^\lambda_p(x)=\tau_p(x)+\sum_j\lambda_jg_{j,p}.$$
--   Let $s\in\mathbb R^J$ with $s_j\ne0$ for all $j$, and define the rescaled emission factors $g'_{j,p}=s_jg_{j,p}$. Then for every price vector $\lambda$:
--
--   1. the Wardrop equilibria are unchanged when prices are divided by the same factors:
--   $$\mathrm{WE}_{g'}\bigl((\lambda_j/s_j)_j\bigr)=\mathrm{WE}_g(\lambda);$$
--   2. total emissions scale with the factors: $G'_j(x)=s_jG_j(x)$ for every flow $x$ and every $j$.
--
--   This change of units is how pollutant-specific step sizes reduce to a single step size. With $s_j=\sqrt{w_j}$, the update $\lambda_j\mapsto\lambda_j+\eta w_j(o_j-B_j)$ in the original units becomes $\lambda'_j\mapsto\lambda'_j+\eta(o'_j-B'_j)$ in the rescaled units, with $\lambda'_j=\lambda_j/s_j$, $o'_j=s_jo_j$ and $B'_j=s_jB_j$. Convergence results for a common step therefore transfer to weighted steps.
--
--   **Formalization Note.** Wardrop equilibria are `Inst.WE` with constant emission rates `Inst.constExt`, and total emissions are `Inst.totalExt`. No sign condition on $s$ or $\lambda$ is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 2 (The model), p. 9 (Definition 2.1; parametrized cost c^λ and total externality G_j); Section 7 (Conclusion), p. 40 (several pollutants)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Change of price units: for `s_j ≠ 0` and rescaled emission factors `g'_j = s_j g_j`, the Wardrop equilibria for prices `λ_j / s_j` under `g'` are exactly those for prices `λ` under `g`, and `G'_j(x) = s_j G_j(x)` (Griesbach et al., arXiv:2508.09280v2: Section 2, p. 9; Section 7, p. 40). -/
theorem price_unit_rescaling_invariance (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g : J → N.Path → ℝ) (s : J → ℝ) (hs : ∀ j, s j ≠ 0) (l : J → ℝ) :
    N.WE τ (Inst.constExt (fun j ip => s j * g j ip)) (fun j => l j / s j) =
        N.WE τ (Inst.constExt g) l ∧
      ∀ j (x : N.Flow), Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x =
        s j * Inst.totalExt (Inst.constExt g) j x := by sorry

end CarbonPricingTraffic
