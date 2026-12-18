-- Prove2me | Theorems.hex_9a.hex_1c.Thm_CarbonPricingTraffic_section_3_2_affine_factor
-- name    : CarbonPricingTraffic.section_3_2_affine_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:00:08.338339+00:00
-- url     : https://prove2.me/theorems/9a1c48b0-b1d6-5c96-850d-ae02a5d00565
-- title:
--   Affine externalities: $\mathrm{PoS}=\sigma=R=4/3$
-- statement:
--   Let $\mathcal C_{\mathrm{aff}}$ be the class (over all instances) of affine, possibly nonseparable functions
--   $$
--   c(x)=A\,x+b,\qquad c_{(i,p)}(x)=\sum_kA_{(i,p),k}\,x_k+b_{(i,p)},
--   $$
--   with $A$ symmetric positive semidefinite, $b\ge0$, and $c\ge0$ on the feasible set $F$. Then
--   $$
--   \mathrm{PoS}(\mathcal C_{\mathrm{aff}})\;=\;\sigma(\mathcal C_{\mathrm{aff}})\;=\;R(\mathcal C_{\mathrm{aff}})\;=\;\tfrac43 .
--   $$
--   Here PoS is the price of stability, $\sigma$ the implementability factor, and $R$ the smoothness bound of Section 3.2.
--
--   So for affine externalities, the smallest factor by which strictly feasible budgets must be relaxed to guarantee implementability is exactly the Roughgarden–Tardos constant $4/3$. This instantiates the remark in Section 3.2 that $\sigma(\mathcal C)$ coincides with the PoA whenever the smoothness bound is tight. The upper bound uses $(1,\tfrac14)$-smoothness of the class. The lower bound uses Pigou's network: one unit of demand on two parallel links with costs $x$ and $1$, where the equilibrium costs $1$ and the optimum $3/4$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2 (pp. 14-17): PoA 4/3 for affine functions (Roughgarden-Tardos), Corollary 3.2, Proposition 3.1, and the chain PoS <= sigma <= R

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Affine externalities: `PoS = σ = R = 4/3`** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2, pp. 14–17: the bound `4/3` of
Roughgarden and Tardos for affine functions, Corollary 3.2, Proposition 3.1 and the chain
`PoS(C) ≤ σ(C) ≤ R(C)` with the remark that `σ(C)` coincides with the PoA when the smoothness bound
is tight). Let `C_aff` be the class of affine functions `c(x) = A x + b` with `A` symmetric positive
semidefinite, `b ≥ 0`, and `c ≥ 0` on `F`. Then its price of stability, its implementability factor
and its smoothness bound all equal `4/3`. -/
theorem section_3_2_affine_factor :
    let C : FunctionClass := fun N c => ∃ (A : N.Path → N.Path → ℝ) (b : N.Flow),
      (∀ i k, A i k = A k i) ∧ (∀ v : N.Flow, 0 ≤ ∑ i, ∑ k, v i * A i k * v k) ∧
      (∀ ip, 0 ≤ b ip) ∧ (∀ x ∈ N.feasible, ∀ ip, 0 ≤ ∑ k, A ip k * x k + b ip) ∧
      c = fun x ip => ∑ k, A ip k * x k + b ip
    priceOfStability C = ENNReal.ofReal (4 / 3) ∧ implementabilityFactor C = ENNReal.ofReal (4 / 3) ∧
      smoothnessBound C = ENNReal.ofReal (4 / 3) := by sorry

end CarbonPricingTraffic
