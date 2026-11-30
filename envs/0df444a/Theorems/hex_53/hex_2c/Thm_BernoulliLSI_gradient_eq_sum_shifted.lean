-- Prove2me | Theorems.hex_53.hex_2c.Thm_BernoulliLSI_gradient_eq_sum_shifted
-- name    : BernoulliLSI.gradient_eq_sum_shifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:20.858342+00:00
-- url     : https://prove2.me/theorems/532c73b5-3657-5ae6-a0d4-1c30631f756e
-- title:
--   Bernoulli LSI: gradient eq sum shifted
-- statement:
--   Key lemma: The gradient term transforms correctly.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1528-L1573
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1528-L1573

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
open EfronSteinApp GaussianPoincare

theorem BernoulliLSI.gradient_eq_sum_shifted {n : ℕ} [NeZero n] {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ε, gradientNormSq n (fun ε' => f (rademacherSumProd n (toRademacher ε'))) ε
      ∂(bernoulliUniform n) =
    ∑ j : Fin n, ∫ x, (f (rademacherSumProd n x) - f (rademacherSumShifted n j x))^2
      ∂(rademacherProductMeasure n) := by sorry
