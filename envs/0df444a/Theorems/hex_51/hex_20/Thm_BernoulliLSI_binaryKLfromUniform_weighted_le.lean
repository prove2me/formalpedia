-- Prove2me | Theorems.hex_51.hex_20.Thm_BernoulliLSI_binaryKLfromUniform_weighted_le
-- name    : BernoulliLSI.binaryKLfromUniform_weighted_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:27.879523+00:00
-- url     : https://prove2.me/theorems/5120621a-55b2-5b89-8884-4019b3e1e91e
-- title:
--   Bernoulli LSI: binary KLfrom Uniform weighted le
-- statement:
--   Weighted convexity of binaryKLfromUniform: D(w₀p₀ + w₁p₁) ≤ w₀D(p₀) + w₁D(p₁)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L697-L705
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L697-L705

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

theorem BernoulliLSI.binaryKLfromUniform_weighted_le {p₀ p₁ w₀ w₁ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw_sum : w₀ + w₁ = 1) :
    binaryKLfromUniform (w₀ * p₀ + w₁ * p₁) ≤
    w₀ * binaryKLfromUniform p₀ + w₁ * binaryKLfromUniform p₁ := by sorry
