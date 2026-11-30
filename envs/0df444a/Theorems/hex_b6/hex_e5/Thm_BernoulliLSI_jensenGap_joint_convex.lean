-- Prove2me | Theorems.hex_b6.hex_e5.Thm_BernoulliLSI_jensenGap_joint_convex
-- name    : BernoulliLSI.jensenGap_joint_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:31.805154+00:00
-- url     : https://prove2.me/theorems/b6e54c25-2dc3-5855-bbe6-c7d8de8e52b9
-- title:
--   Bernoulli LSI: jensen Gap joint convex
-- statement:
--   Key: Joint convexity of the Jensen gap function.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L764-L934
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L764-L934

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

theorem BernoulliLSI.jensenGap_joint_convex (x₀ x₁ y₀ y₁ : ℝ)
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) :
    2 * jensenGap ((x₀ + x₁) / 2) ((y₀ + y₁) / 2) ≤ jensenGap x₀ y₀ + jensenGap x₁ y₁ := by sorry
