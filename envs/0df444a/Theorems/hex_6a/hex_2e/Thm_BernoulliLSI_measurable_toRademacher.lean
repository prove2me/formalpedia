-- Prove2me | Theorems.hex_6a.hex_2e.Thm_BernoulliLSI_measurable_toRademacher
-- name    : BernoulliLSI.measurable_toRademacher
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:54.688144+00:00
-- url     : https://prove2.me/theorems/6a2e746d-5cda-59fa-9650-ff59caef5037
-- title:
--   Bernoulli LSI: measurable to Rademacher
-- statement:
--   toRademacher is measurable since Fin n → Bool is finite
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1312-L1313
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1312-L1313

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

theorem BernoulliLSI.measurable_toRademacher {n : ℕ} : Measurable (toRademacher (n := n)) := by sorry
