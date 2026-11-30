-- Prove2me | Theorems.hex_59.hex_f9.Thm_BernoulliLSI_fin_succ_eq_snoc
-- name    : BernoulliLSI.fin_succ_eq_snoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:38.5599+00:00
-- url     : https://prove2.me/theorems/59f9f25c-dbba-55f5-8fc4-a148e05f36b0
-- title:
--   Bernoulli LSI: fin succ eq snoc
-- statement:
--   For any ε : Fin (n+1) → Bool, we can write it as snoc ε' b
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L314-L328
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L314-L328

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

theorem BernoulliLSI.fin_succ_eq_snoc {n : ℕ} (ε : Fin (n + 1) → Bool) :
    ε = Fin.snoc (fun i => ε (Fin.castSucc i)) (ε (Fin.last n)) := by sorry
