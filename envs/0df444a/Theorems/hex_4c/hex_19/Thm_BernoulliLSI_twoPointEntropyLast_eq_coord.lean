-- Prove2me | Theorems.hex_4c.hex_19.Thm_BernoulliLSI_twoPointEntropyLast_eq_coord
-- name    : BernoulliLSI.twoPointEntropyLast_eq_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:40.986756+00:00
-- url     : https://prove2.me/theorems/4c193e1e-f370-546e-a304-605239f9cde8
-- title:
--   Bernoulli LSI: two Point Entropy Last eq coord
-- statement:
--   The two-point entropy using twoPointEntropyCoord at the last coordinate
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L568-L576
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L568-L576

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

theorem BernoulliLSI.twoPointEntropyLast_eq_coord {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ)
    (ε' : Fin n → Bool) (b : Bool) :
    twoPointEntropyLast f ε' =
    let ε := Fin.snoc ε' b
    let a := f ε
    let c := f (flipCoord (Fin.last n) ε)
    (a * log a + c * log c) / 2 - (a + c) / 2 * log ((a + c) / 2) := by sorry
