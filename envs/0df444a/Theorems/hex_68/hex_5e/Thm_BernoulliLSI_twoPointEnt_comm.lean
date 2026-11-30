-- Prove2me | Theorems.hex_68.hex_5e.Thm_BernoulliLSI_twoPointEnt_comm
-- name    : BernoulliLSI.twoPointEnt_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:54.055573+00:00
-- url     : https://prove2.me/theorems/685ee2fc-f428-5f5e-b369-cedbbfe7fa04
-- title:
--   Bernoulli LSI: two Point Ent comm
-- statement:
--   Two-point entropy is symmetric
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L633-L637
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L633-L637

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

theorem BernoulliLSI.twoPointEnt_comm (a b : ℝ) : twoPointEnt a b = twoPointEnt b a := by sorry
