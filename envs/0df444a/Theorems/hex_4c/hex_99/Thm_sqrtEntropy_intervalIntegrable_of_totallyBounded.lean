-- Prove2me | Theorems.hex_4c.hex_99.Thm_sqrtEntropy_intervalIntegrable_of_totallyBounded
-- name    : sqrtEntropy_intervalIntegrable_of_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:08:12.767276+00:00
-- url     : https://prove2.me/theorems/4c991dc5-9091-5d41-ba4c-80a8dc4bc404
-- title:
--   sqrt Entropy interval Integrable of totally Bounded: sqrt Entropy interval Integrable of totally Bounded
-- statement:
--   sqrtEntropy is integrable on any interval [a, b] with 0 < min a b for totally bounded sets.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L560-L575
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L560-L575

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

theorem sqrtEntropy_intervalIntegrable_of_totallyBounded {s : Set A} (hs : TotallyBounded s)
    {a b : ℝ} (ha : 0 < min a b) :
    IntervalIntegrable (fun x => sqrtEntropy x s) MeasureTheory.volume a b := by sorry
