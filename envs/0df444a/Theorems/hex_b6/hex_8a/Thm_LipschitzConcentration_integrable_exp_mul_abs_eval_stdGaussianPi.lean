-- Prove2me | Theorems.hex_b6.hex_8a.Thm_LipschitzConcentration_integrable_exp_mul_abs_eval_stdGaussianPi
-- name    : LipschitzConcentration.integrable_exp_mul_abs_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:52:53.789256+00:00
-- url     : https://prove2.me/theorems/b68ab0e3-8383-5c99-a4bd-04770e100283
-- title:
--   Lipschitz Concentration: integrable exp mul abs eval std Gaussian Pi
-- statement:
--   Integrability of exp(t * |w_i|) under stdGaussianPi.
--   Key insight: exp(t * |x|) ≤ exp(t * x) + exp(-t * x)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L46-L69
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L46-L69

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}

theorem LipschitzConcentration.integrable_exp_mul_abs_eval_stdGaussianPi (t : ℝ) (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => exp (t * |w i|)) (GaussianMeasure.stdGaussianPi n) := by sorry
