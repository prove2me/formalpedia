-- Prove2me | Theorems.hex_b2.hex_12.Thm_BernoulliLSI_twoPointEntropyCoord_condMeanSqrt_le
-- name    : BernoulliLSI.twoPointEntropyCoord_condMeanSqrt_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:01.961182+00:00
-- url     : https://prove2.me/theorems/b2128fda-0bba-5853-92aa-9a647ceecf84
-- title:
--   Bernoulli LSI: two Point Entropy Coord cond Mean Sqrt le
-- statement:
--   Joint convexity bound for twoPointEntropyCoord applied to condMeanSqrt
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1040-L1076
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1040-L1076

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

theorem BernoulliLSI.twoPointEntropyCoord_condMeanSqrt_le {n : ℕ} (j : Fin n)
    (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    twoPointEntropyCoord j (condMeanSqrt h) ε' ≤
    (twoPointEntropyCoord j (sliceTrue h) ε' + twoPointEntropyCoord j (sliceFalse h) ε') / 2 := by sorry
