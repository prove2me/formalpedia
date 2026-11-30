-- Prove2me | Theorems.hex_6f.hex_11.Thm_BernoulliLSI_bernoulli_integral_eq_rademacher_integral
-- name    : BernoulliLSI.bernoulli_integral_eq_rademacher_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:28:10.778054+00:00
-- url     : https://prove2.me/theorems/6f1137c8-36f5-5328-bf26-ad8556ba970d
-- title:
--   Bernoulli LSI: bernoulli integral eq rademacher integral
-- statement:
--   Key lemma: The integral of f(S_n(toRademacher ε)) over bernoulliUniform equals
--       the integral of f(S_n(x)) over rademacherProductMeasure.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1496-L1504
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1496-L1504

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

theorem BernoulliLSI.bernoulli_integral_eq_rademacher_integral {n : ℕ} [NeZero n]
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ε, f (rademacherSumProd n (toRademacher ε)) ∂(bernoulliUniform n) =
    ∫ x, f (rademacherSumProd n x) ∂(rademacherProductMeasure n) := by sorry
