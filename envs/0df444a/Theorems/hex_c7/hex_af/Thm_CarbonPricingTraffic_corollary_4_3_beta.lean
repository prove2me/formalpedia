-- Prove2me | Theorems.hex_c7.hex_af.Thm_CarbonPricingTraffic_corollary_4_3_beta
-- name    : CarbonPricingTraffic.corollary_4_3_beta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:18:52.07565+00:00
-- url     : https://prove2.me/theorems/c7af686d-231b-5665-abc4-aa7178af1ce7
-- title:
--   Corollary 4.3: properties of $\beta(d)=d/(d+1)^{(d+1)/d}$
-- statement:
--   Let $\beta(0)=0$ and, for $d>0$,
--   $$
--   \beta(d)=\frac{d}{(d+1)^{(d+1)/d}} .
--   $$
--   Then:
--
--   1. $0\le\beta(d)<1$ for every $d\ge0$;
--   2. $\beta$ is nondecreasing on $[0,\infty)$: $0\le\kappa\le d$ implies $\beta(\kappa)\le\beta(d)$;
--   3. for $\kappa>0$ and $s=(\kappa+1)^{1/\kappa}$,
--   $$
--   s^{\kappa}=\kappa+1\qquad\text{and}\qquad\frac{\kappa}{s}=\beta(\kappa)\,(\kappa+1).
--   $$
--
--   In the proof of Corollary 4.3, the identities in 3 turn the inequality $s\langle g^{[\kappa]}_j(x),y\rangle\le s^{\kappa+1}\Psi^{[\kappa]}_j(y)+\kappa\Psi^{[\kappa]}_j(x)$ into $(1,\beta(\kappa))$-smoothness of each homogeneous part. Monotonicity 2 lets these be summed into $(1,\beta(d_j))$-smoothness of $g_j$, with $d_j=\max K_j$. The bound $\beta<1$ makes the scaled budget $B_j/(1-\beta(d_j))$ finite. The same constant appears in Roughgarden's price-of-anarchy bound for polynomial latencies.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.3 and its proof, p. 23 (definition of β(d), choice s = (κ+1)^{1/κ}, 'β(κ) is nondecreasing in κ')

import Mathlib
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **The constant `β(d)` of Corollary 4.3** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, p. 23). For `β(0) = 0` and
`β(d) = d / (d+1)^{(d+1)/d}` (`d > 0`): `0 ≤ β(d) < 1` for `d ≥ 0`; `β` is nondecreasing on
`[0, ∞)`; and for `κ > 0` the choice `s = (κ+1)^{1/κ}` satisfies `s^κ = κ + 1` and
`κ / s = β(κ) (κ + 1)`, the two identities used to derive `(1, β(κ))`-smoothness. -/
theorem corollary_4_3_beta (κ d : ℝ) :
    (0 ≤ d → 0 ≤ betaFn d ∧ betaFn d < 1) ∧
    (0 ≤ κ → κ ≤ d → betaFn κ ≤ betaFn d) ∧
    (0 < κ → ((κ + 1) ^ (1 / κ)) ^ κ = κ + 1 ∧
      κ / (κ + 1) ^ (1 / κ) = betaFn κ * (κ + 1)) := by sorry

end CarbonPricingTraffic
