-- Prove2me | Theorems.hex_a3.hex_07.Thm_GaussianMeasure_iIndepFun_mul_eval_stdGaussianPi
-- name    : GaussianMeasure.iIndepFun_mul_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:37.576475+00:00
-- url     : https://prove2.me/theorems/a3075bdb-d93e-5afd-8cd8-2af5bb1beb2f
-- title:
--   Gaussian Measure: i Indep Fun mul eval std Gaussian Pi
-- statement:
--   Independence of scaled coordinates
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L150-L154
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L150-L154

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.iIndepFun_mul_eval_stdGaussianPi (a : Fin n → ℝ) :
    iIndepFun (fun i (w : Fin n → ℝ) => a i * w i) (stdGaussianPi n) := by sorry
