-- Prove2me | Theorems.hex_4f.hex_fa.Thm_sqrt_log_mul_le
-- name    : sqrt_log_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:37.23671+00:00
-- url     : https://prove2.me/theorems/4ffa8602-de40-5d3d-92a7-026d746000f2
-- title:
--   sqrt log mul le: sqrt log mul le
-- statement:
--   Helper: √(log (a * b)) ≤ √(log a) + √(log b) for a, b ≥ 1.
--       Used for bounding edge cardinalities in the Dudley chaining argument.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L310-L344
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L310-L344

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

theorem sqrt_log_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.sqrt (Real.log (a * b)) ≤ Real.sqrt (Real.log a) + Real.sqrt (Real.log b) := by sorry
