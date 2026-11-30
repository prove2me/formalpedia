-- Prove2me | Theorems.hex_9e.hex_77.Thm_BernoulliLSI_twoPointEntropyCoord_castSucc_eq_slice
-- name    : BernoulliLSI.twoPointEntropyCoord_castSucc_eq_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:17.640537+00:00
-- url     : https://prove2.me/theorems/9e7714dd-429a-58e3-ac17-b42edcba97ba
-- title:
--   Bernoulli LSI: two Point Entropy Coord cast Succ eq slice
-- statement:
--   twoPointEntropyCoord at castSucc j equals the coord for the slice
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1000-L1009
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1000-L1009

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

theorem BernoulliLSI.twoPointEntropyCoord_castSucc_eq_slice {n : ℕ} (j : Fin n)
    (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) (b : Bool) :
    twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' b) =
    twoPointEntropyCoord j (if b then sliceTrue h else sliceFalse h) ε' := by sorry
