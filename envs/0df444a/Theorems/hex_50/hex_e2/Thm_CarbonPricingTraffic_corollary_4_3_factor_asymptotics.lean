-- Prove2me | Theorems.hex_50.hex_e2.Thm_CarbonPricingTraffic_corollary_4_3_factor_asymptotics
-- name    : CarbonPricingTraffic.corollary_4_3_factor_asymptotics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:13:21.697115+00:00
-- url     : https://prove2.me/theorems/50e28a5b-1ccd-526d-b030-522b02be09a5
-- title:
--   The smoothness relaxation factor grows like $d/\log d$
-- statement:
--   Let $\beta(d)=d/(d+1)^{(d+1)/d}$ for $d>0$ be the smoothness constant of Corollary 4.3, so that $1/(1-\beta(d))$ is the budget relaxation factor for externalities that are polynomials of degree at most $d$. Then:
--
--   1. For every $d>0$,
--   $$
--   \frac{d}{1+\log(d+1)}\ \le\ \frac1{1-\beta(d)}\ \le\ 1+\frac{d}{\log(d+1)} .
--   $$
--   2. Consequently
--   $$
--   \lim_{d\to\infty}\frac{1}{1-\beta(d)}\cdot\frac{\log(d+1)}{d}=1,
--   $$
--   that is, $\dfrac1{1-\beta(d)}\sim\dfrac d{\log d}$.
--
--   The source notes that this factor coincides with the classical price-of-anarchy bound for polynomial latencies of degree $d$. The statement gives its exact first-order growth $d/\log d$, sublinear in $d$ and strictly below the factor $d+1$ from the convex-programming construction.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.3 (p. 23) and the preceding remark (factor sublinear in the maximum degree, equal to the classical price of anarchy bound)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Asymptotics of the smoothness relaxation factor** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.3, p. 23, and the remark before it
that the factor is "the same as the classical price of anarchy bound"). With
`β(d) = d / (d+1)^{(d+1)/d}`, for every `d > 0`
`d / (1 + log(d + 1)) ≤ 1/(1 - β(d)) ≤ 1 + d / log(d + 1)`, and
`1/(1 - β(d)) · log(d + 1) / d → 1` as `d → ∞`, i.e. `1/(1 - β(d)) ~ d / log d`. -/
theorem corollary_4_3_factor_asymptotics :
    (∀ d : ℝ, 0 < d → d / (1 + Real.log (d + 1)) ≤ 1 / (1 - betaFn d) ∧
        1 / (1 - betaFn d) ≤ 1 + d / Real.log (d + 1)) ∧
      Filter.Tendsto (fun d : ℝ => 1 / (1 - betaFn d) * Real.log (d + 1) / d) Filter.atTop (nhds 1) := by sorry

end CarbonPricingTraffic
