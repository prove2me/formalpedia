-- Prove2me | Theorems.hex_6a.hex_94.Thm_BernoulliLSI_integral_gradientNormSq_eq_sum
-- name    : BernoulliLSI.integral_gradientNormSq_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:54.857915+00:00
-- url     : https://prove2.me/theorems/6a945051-63ef-5e9e-a5fc-7e042b0eabef
-- title:
--   Bernoulli LSI: integral gradient Norm Sq eq sum
-- statement:
--   The gradient sum splits into individual coordinate contributions
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L412-L418
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L412-L418

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}

theorem BernoulliLSI.integral_gradientNormSq_eq_sum {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    ∫ ε, gradientNormSq n h ε ∂(bernoulliUniform n) =
    ∑ j : Fin n, ∫ ε, (h ε - h (flipCoord j ε))^2 ∂(bernoulliUniform n) := by sorry
