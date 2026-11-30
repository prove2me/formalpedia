-- Prove2me | Theorems.hex_c3.hex_7e.Thm_ActuarialValuation_exVariance_nonneg
-- name    : ActuarialValuation.exVariance_nonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:08:25.503559+00:00
-- url     : https://prove2.me/theorems/c37e22f0-8a25-44f6-a4f0-27bf4a772e61
-- title:
--   Extreme claim quantiles, threshold stability and expected shortfall: exVariance_nonneg
-- statement:
--   Finite-variance GPD parameter regime yields nonnegative claim variance. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   q_p=\frac{\sigma}{\xi}\left((1-p)^{-\xi}-1\right),\quad \text{ES}_p=\frac{q_p+\sigma}{1-\xi}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 3. NIST, Conditional Mean Exceedance: generalized Pareto distribution, https://itl.nist.gov/div898/software/dataplot/refman1/auxillar/cme.htm; NIST, Extreme Value Type I Distribution, https://www.itl.nist.gov/div898/handbook/eda/section3/eda366g.htm; Annual Review of Statistics, Extreme Value Analysis for Financial Risk Management, https://doi.org/10.1146/annurev-statistics-042720-015705. Parent topic: Generalized Pareto survival and quantiles, threshold excess stability, expected shortfall, Gumbel and positive-shape GEV loss maxima. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://itl.nist.gov/div898/software/dataplot/refman1/auxillar/cme.htm

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_3a.hex_93.Def_actuarial_exVariance

namespace ActuarialValuation

theorem exVariance_nonneg (xi sigma : ℝ) (hxi : xi<1/2) : 0≤exVariance xi sigma := by sorry

end ActuarialValuation
