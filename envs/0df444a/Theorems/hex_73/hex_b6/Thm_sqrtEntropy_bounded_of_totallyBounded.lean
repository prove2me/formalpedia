-- Prove2me | Theorems.hex_73.hex_b6.Thm_sqrtEntropy_bounded_of_totallyBounded
-- name    : sqrtEntropy_bounded_of_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:08:07.423857+00:00
-- url     : https://prove2.me/theorems/73b6dac8-16b6-5aa2-ae9e-7f190e92f002
-- title:
--   sqrt Entropy bounded of totally Bounded: sqrt Entropy bounded of totally Bounded
-- statement:
--   For a totally bounded set, sqrtEntropy is bounded on [δ, D] for any δ > 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L544-L549
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L544-L549

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem sqrtEntropy_bounded_of_totallyBounded {s : Set A} (hs : TotallyBounded s)
    {δ D : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc δ D, sqrtEntropy x s ≤ M := by sorry
