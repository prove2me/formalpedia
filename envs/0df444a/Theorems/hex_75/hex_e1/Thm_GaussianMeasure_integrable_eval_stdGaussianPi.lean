-- Prove2me | Theorems.hex_75.hex_e1.Thm_GaussianMeasure_integrable_eval_stdGaussianPi
-- name    : GaussianMeasure.integrable_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:07.567647+00:00
-- url     : https://prove2.me/theorems/75e11065-e591-5770-a09e-19e8dbeb7e00
-- title:
--   Gaussian Measure: integrable eval std Gaussian Pi
-- statement:
--   Integrability of coordinate projections over stdGaussianPi
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L347-L357
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L347-L357

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.integrable_eval_stdGaussianPi (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => w i) (stdGaussianPi n) := by sorry
