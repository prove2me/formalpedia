-- Prove2me | Theorems.hex_b2.hex_c9.Thm_BernoulliLSI_twoPointEnt_midpoint_convex
-- name    : BernoulliLSI.twoPointEnt_midpoint_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:34.800347+00:00
-- url     : https://prove2.me/theorems/b2c9ba55-de79-5c09-8e9e-6d4a5f742e7a
-- title:
--   Bernoulli LSI: two Point Ent midpoint convex
-- statement:
--   Two-point entropy is jointly convex: the midpoint inequality.
--
--   This is the key lemma for Han's inequality. For nonnegative a₀, a₁, b₀, b₁:
--     twoPointEnt((a₀+a₁)/2, (b₀+b₁)/2) ≤ (twoPointEnt(a₀,b₀) + twoPointEnt(a₁,b₁))/2
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L940-L949
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L940-L949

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

theorem BernoulliLSI.twoPointEnt_midpoint_convex (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    twoPointEnt ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) ≤
    (twoPointEnt a₀ b₀ + twoPointEnt a₁ b₁) / 2 := by sorry
