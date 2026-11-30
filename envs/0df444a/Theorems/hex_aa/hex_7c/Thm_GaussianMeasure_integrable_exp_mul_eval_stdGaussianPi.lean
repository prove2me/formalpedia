-- Prove2me | Theorems.hex_aa.hex_7c.Thm_GaussianMeasure_integrable_exp_mul_eval_stdGaussianPi
-- name    : GaussianMeasure.integrable_exp_mul_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:34.582291+00:00
-- url     : https://prove2.me/theorems/aa7cd044-513e-54e4-a180-74252a11f7b1
-- title:
--   Gaussian Measure: integrable exp mul eval std Gaussian Pi
-- statement:
--   Integrability of exp(t * w_i) under stdGaussianPi
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L110-L118
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L110-L118

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.integrable_exp_mul_eval_stdGaussianPi (i : Fin n) (t : ℝ) :
    Integrable (fun w : Fin n → ℝ => exp (t * w i)) (stdGaussianPi n) := by sorry
