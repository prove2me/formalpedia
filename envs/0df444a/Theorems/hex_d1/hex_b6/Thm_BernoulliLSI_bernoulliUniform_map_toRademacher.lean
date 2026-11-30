-- Prove2me | Theorems.hex_d1.hex_b6.Thm_BernoulliLSI_bernoulliUniform_map_toRademacher
-- name    : BernoulliLSI.bernoulliUniform_map_toRademacher
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:11.520657+00:00
-- url     : https://prove2.me/theorems/d1b6d14b-caf7-534e-8b8f-4dea47017dba
-- title:
--   Bernoulli LSI: bernoulli Uniform map to Rademacher
-- statement:
--   Key lemma: The bernoulliUniform measure pushes forward to rademacherProductMeasure via toRademacher.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1325-L1492
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1325-L1492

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

theorem BernoulliLSI.bernoulliUniform_map_toRademacher {n : ℕ} :
    (bernoulliUniform n).map toRademacher = rademacherProductMeasure n := by sorry
