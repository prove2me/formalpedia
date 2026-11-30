-- Prove2me | Theorems.hex_a5.hex_b9.Thm_GaussianMeasure_integrable_exp_mul_mul_eval_stdGaussianPi
-- name    : GaussianMeasure.integrable_exp_mul_mul_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:41.136189+00:00
-- url     : https://prove2.me/theorems/a5b95d08-41e5-5401-8253-49f8bf5a776c
-- title:
--   Gaussian Measure: integrable exp mul mul eval std Gaussian Pi
-- statement:
--   Integrability of exp(t * (a * w_i)) under stdGaussianPi
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L157-L162
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L157-L162

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.integrable_exp_mul_mul_eval_stdGaussianPi (a : ℝ) (i : Fin n) (t : ℝ) :
    Integrable (fun w : Fin n → ℝ => exp (t * (a * w i))) (stdGaussianPi n) := by sorry
