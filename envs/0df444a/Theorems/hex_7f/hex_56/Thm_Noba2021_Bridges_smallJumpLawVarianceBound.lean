-- Prove2me | Theorems.hex_7f.hex_56.Thm_Noba2021_Bridges_smallJumpLawVarianceBound
-- name    : Noba2021.Bridges.smallJumpLawVarianceBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:56:39.241146+00:00
-- url     : https://prove2.me/theorems/7f568020-37b1-5bed-ad13-ed9080b57280
-- title:
--   Uniform small-jump variance bound from compensated characteristic law
-- statement:
--   Quadratic bounds for the compensated exponent and its exponential imply the variance is at most four times time times the restricted jump energy.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Theorems.hex_1e.hex_00.Thm_Noba2021_Bridges_compensatedSmallExponentQuadratic
import Theorems.hex_b7.hex_d1.Thm_Noba2021_Bridges_secondMomentFromCharFunQuadratic
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.smallJumpLawVarianceBound (ν N : Measure ℝ) [IsProbabilityMeasure N]
    (hν : Integrable (fun z : ℝ => z^2) ν) (hN : Integrable (fun z : ℝ => z^2) N)
    (hS : ∀ᵐ z ∂ν, |z|<1) (t : ℝ) (ht : 0≤t)
    (h : ∀ ξ : ℝ, charFun N ξ =
      Complex.exp ((t:ℂ)*(∫ z, levyCompensatedIntegrand ξ z ∂ν))) :
    (∫ z, z^2 ∂N) ≤ 4*t*(∫ z, z^2 ∂ν) := by sorry
