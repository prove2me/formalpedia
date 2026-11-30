-- Prove2me | Theorems.hex_9e.hex_40.Thm_BernoulliLSI_toRademacher_injective
-- name    : BernoulliLSI.toRademacher_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:11.347344+00:00
-- url     : https://prove2.me/theorems/9e406546-ac18-5d2c-a6f7-4239920bf0e5
-- title:
--   Bernoulli LSI: to Rademacher injective
-- statement:
--   toRademacher is injective
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1261-L1267
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1261-L1267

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

theorem BernoulliLSI.toRademacher_injective (n : ℕ) : Function.Injective (toRademacher (n := n)) := by sorry
