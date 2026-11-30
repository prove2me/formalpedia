-- Prove2me | Theorems.hex_d4.hex_f5.Thm_BernoulliLSI_avg_twoPointEntropyCoord_last
-- name    : BernoulliLSI.avg_twoPointEntropyCoord_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:57.187158+00:00
-- url     : https://prove2.me/theorems/d4f594a1-1d95-5f99-91e5-2fcabaaed5ee
-- title:
--   Bernoulli LSI: avg two Point Entropy Coord last
-- statement:
--   Average of twoPointEntropyCoord at last coordinate over b equals E[twoPointEntropyLast (h²)]
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L982-L989
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L982-L989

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

theorem BernoulliLSI.avg_twoPointEntropyCoord_last {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    (twoPointEntropyCoord (Fin.last n) h (Fin.snoc ε' true) +
     twoPointEntropyCoord (Fin.last n) h (Fin.snoc ε' false)) / 2 =
    twoPointEntropyLast (fun ε => (h ε)^2) ε' := by sorry
