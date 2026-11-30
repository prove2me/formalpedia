-- Prove2me | Theorems.hex_67.hex_db.Thm_BernoulliLSI_last_coord_gradient_bound
-- name    : BernoulliLSI.last_coord_gradient_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:47.86903+00:00
-- url     : https://prove2.me/theorems/67db6eb7-95f5-50d2-9187-aa519a557416
-- title:
--   Bernoulli LSI: last coord gradient bound
-- statement:
--   Key bound: The gradient contribution from the last coordinate equals the difference squared
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L390-L394
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L390-L394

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

theorem BernoulliLSI.last_coord_gradient_bound {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ)
    (ε' : Fin n → Bool) (b : Bool) :
    (h (Fin.snoc ε' b) - h (flipCoord (Fin.last n) (Fin.snoc ε' b)))^2 =
    (h (Fin.snoc ε' b) - h (Fin.snoc ε' (!b)))^2 := by sorry
