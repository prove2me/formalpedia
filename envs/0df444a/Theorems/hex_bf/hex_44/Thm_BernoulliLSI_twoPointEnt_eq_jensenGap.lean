-- Prove2me | Theorems.hex_bf.hex_44.Thm_BernoulliLSI_twoPointEnt_eq_jensenGap
-- name    : BernoulliLSI.twoPointEnt_eq_jensenGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:26.82829+00:00
-- url     : https://prove2.me/theorems/bf44e1f5-4e94-5809-b685-8b458856677c
-- title:
--   Bernoulli LSI: two Point Ent eq jensen Gap
-- statement:
--   twoPointEnt expressed in terms of Jensen gap
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L650-L652
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L650-L652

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

theorem BernoulliLSI.twoPointEnt_eq_jensenGap (a b : ℝ) : twoPointEnt a b = jensenGap a b := by sorry
