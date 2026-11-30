-- Prove2me | Theorems.hex_90.hex_b2.Thm_BernoulliLSI_twoPointEntropyCoord_last_eq_twoPointEntropyLast
-- name    : BernoulliLSI.twoPointEntropyCoord_last_eq_twoPointEntropyLast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:52.807274+00:00
-- url     : https://prove2.me/theorems/90b2fe3c-8476-5e4a-a5ad-7bfe41964807
-- title:
--   Bernoulli LSI: two Point Entropy Coord last eq two Point Entropy Last
-- statement:
--   twoPointEntropyCoord at last coordinate equals twoPointEntropyLast
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L972-L979
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L972-L979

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

theorem BernoulliLSI.twoPointEntropyCoord_last_eq_twoPointEntropyLast {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ)
    (ε' : Fin n → Bool) (b : Bool) :
    twoPointEntropyCoord (Fin.last n) h (Fin.snoc ε' b) =
    twoPointEnt ((h (Fin.snoc ε' true))^2) ((h (Fin.snoc ε' false))^2) := by sorry
