-- Prove2me | Theorems.hex_bc.hex_ee.Thm_GaussianMeasure_integrable_sq_eval_stdGaussianPi
-- name    : GaussianMeasure.integrable_sq_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:42.382922+00:00
-- url     : https://prove2.me/theorems/bceea00a-8a40-56d7-94f5-36e8cde0f376
-- title:
--   Gaussian Measure: integrable sq eval std Gaussian Pi
-- statement:
--   Integrability of (w i)^2 over stdGaussianPi.
--   Uses the fact that exp(t * w_i) is integrable for all t, which implies all polynomial moments exist.
--   Key bound: |x|^2 ≤ 4 * max(exp(x), exp(-x)) ≤ 4 * (exp(x) + exp(-x)).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L362-L388
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L362-L388

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.integrable_sq_eval_stdGaussianPi (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => (w i) ^ 2) (stdGaussianPi n) := by sorry
