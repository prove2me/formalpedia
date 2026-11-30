-- Prove2me | Theorems.hex_d2.hex_b0.Thm_BernoulliLSI_avg_twoPointEntropyCoord_castSucc
-- name    : BernoulliLSI.avg_twoPointEntropyCoord_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:27:23.61903+00:00
-- url     : https://prove2.me/theorems/d2b0376f-0b12-5339-bbd2-ff337bc29e24
-- title:
--   Bernoulli LSI: avg two Point Entropy Coord cast Succ
-- statement:
--   Average of twoPointEntropyCoord at castSucc j equals average of slices
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1012-L1019
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1012-L1019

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

theorem BernoulliLSI.avg_twoPointEntropyCoord_castSucc {n : ℕ} (j : Fin n)
    (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    (twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' true) +
     twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' false)) / 2 =
    (twoPointEntropyCoord j (sliceTrue h) ε' + twoPointEntropyCoord j (sliceFalse h) ε') / 2 := by sorry
