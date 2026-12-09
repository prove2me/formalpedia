-- Prove2me | Theorems.hex_b7.hex_d1.Thm_Noba2021_Bridges_secondMomentFromCharFunQuadratic
-- name    : Noba2021.Bridges.secondMomentFromCharFunQuadratic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:50:14.36837+00:00
-- url     : https://prove2.me/theorems/b7d111f1-1d9f-587c-b0ad-0489b5b1f563
-- title:
--   Finite second moment bound from the characteristic function
-- statement:
--   Read the normalized cosine expectation from the real part of the characteristic function and pass the quadratic bound to the second-moment limit.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_c6.hex_b7.Thm_Noba2021_Bridges_cosineSecondMomentLimit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.secondMomentFromCharFunQuadratic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : Integrable (fun z : ℝ => z^2) μ) (C : ℝ)
    (h : ∀ᶠ ξ : ℝ in 𝓝[≠] (0:ℝ), ‖1-charFun μ ξ‖ ≤ C*ξ^2) :
    (∫ z, z^2 ∂μ) ≤ 2*C := by sorry
