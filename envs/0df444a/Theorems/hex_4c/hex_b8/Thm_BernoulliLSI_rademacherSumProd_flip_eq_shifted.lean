-- Prove2me | Theorems.hex_4c.hex_b8.Thm_BernoulliLSI_rademacherSumProd_flip_eq_shifted
-- name    : BernoulliLSI.rademacherSumProd_flip_eq_shifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:15.032348+00:00
-- url     : https://prove2.me/theorems/4cb8656b-421c-554d-a260-1ec15befabba
-- title:
--   Bernoulli LSI: rademacher Sum Prod flip eq shifted
-- statement:
--   The Rademacher sum after coordinate flip equals the shifted sum
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1281-L1309
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1281-L1309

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

theorem BernoulliLSI.rademacherSumProd_flip_eq_shifted {n : ℕ} [NeZero n] (j : Fin n)
    (x : RademacherSpace n) (_hx : x j = 1 ∨ x j = -1) :
    rademacherSumProd n (Function.update x j (-x j)) = rademacherSumShifted n j x := by sorry
