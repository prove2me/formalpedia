-- Prove2me | Theorems.hex_db.hex_12.Thm_GaussianMeasure_integral_linear_stdGaussianPi_eq_zero
-- name    : GaussianMeasure.integral_linear_stdGaussianPi_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:11.282914+00:00
-- url     : https://prove2.me/theorems/db122a7b-bf0f-5d68-93a7-4e18fecf7495
-- title:
--   Gaussian Measure: integral linear std Gaussian Pi eq zero
-- statement:
--   Expectation of linear combination is 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L405-L410
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L405-L410

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.integral_linear_stdGaussianPi_eq_zero (a : Fin n → ℝ) :
    ∫ w, ∑ i, a i * w i ∂(stdGaussianPi n) = 0 := by sorry
