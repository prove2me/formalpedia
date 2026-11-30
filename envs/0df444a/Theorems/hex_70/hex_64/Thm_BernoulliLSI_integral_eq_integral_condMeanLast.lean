-- Prove2me | Theorems.hex_70.hex_64.Thm_BernoulliLSI_integral_eq_integral_condMeanLast
-- name    : BernoulliLSI.integral_eq_integral_condMeanLast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:11.716967+00:00
-- url     : https://prove2.me/theorems/706434fb-aa33-5565-9235-82398382114e
-- title:
--   Bernoulli LSI: integral eq integral cond Mean Last
-- statement:
--   Integral over n+1 dimensional cube equals integral of condMeanLast over n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L579-L582
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L579-L582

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

theorem BernoulliLSI.integral_eq_integral_condMeanLast {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∫ ε, f ε ∂(bernoulliUniform (n+1)) = ∫ ε', condMeanLast f ε' ∂(bernoulliUniform n) := by sorry
