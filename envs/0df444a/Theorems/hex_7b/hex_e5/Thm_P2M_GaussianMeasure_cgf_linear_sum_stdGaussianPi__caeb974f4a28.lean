-- Prove2me | Theorems.hex_7b.hex_e5.Thm_P2M_GaussianMeasure_cgf_linear_sum_stdGaussianPi__caeb974f4a28
-- name    : P2M_GaussianMeasure_cgf_linear_sum_stdGaussianPi__caeb974f4a28
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:56.457244+00:00
-- url     : https://prove2.me/theorems/7be51d5d-f0fe-5d32-a077-f28ff62824a1
-- title:
--   P2 M Gaussian Measure cgf linear sum std Gaussian Pi  caeb974f4a28: P2 M Gaussian Measure cgf linear sum std Gaussian Pi  caeb974f4a28
-- statement:
--   Simplified CGF formula for linear sum
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L189-L199
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L189-L199

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem P2M_GaussianMeasure_cgf_linear_sum_stdGaussianPi__caeb974f4a28 (a : Fin n → ℝ) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => ∑ i, a i * w i) (stdGaussianPi n) t =
      t^2 * (∑ i : Fin n, (a i)^2) / 2 := by sorry

alias «GaussianMeasure».«cgf_linear_sum_stdGaussianPi'» := P2M_GaussianMeasure_cgf_linear_sum_stdGaussianPi__caeb974f4a28
