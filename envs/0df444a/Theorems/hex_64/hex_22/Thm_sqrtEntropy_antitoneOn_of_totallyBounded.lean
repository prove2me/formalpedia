-- Prove2me | Theorems.hex_64.hex_22.Thm_sqrtEntropy_antitoneOn_of_totallyBounded
-- name    : sqrtEntropy_antitoneOn_of_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:08:09.754439+00:00
-- url     : https://prove2.me/theorems/64221496-65ef-5816-98ed-f6a6936ef716
-- title:
--   sqrt Entropy antitone On of totally Bounded: sqrt Entropy antitone On of totally Bounded
-- statement:
--   For totally bounded sets, sqrtEntropy is antitone on any interval [a, D] with a > 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L552-L557
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L552-L557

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

theorem sqrtEntropy_antitoneOn_of_totallyBounded {s : Set A} (hs : TotallyBounded s)
    {a D : ℝ} (ha : 0 < a) :
    AntitoneOn (fun x => sqrtEntropy x s) (Set.Icc a D) := by sorry
