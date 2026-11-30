-- Prove2me | Theorems.hex_84.hex_0a.Thm_entropyIntegralTrunc_le_entropyIntegral
-- name    : entropyIntegralTrunc_le_entropyIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:10.741229+00:00
-- url     : https://prove2.me/theorems/840a1ae0-8f9e-5852-a7a9-36b5d987d452
-- title:
--   entropy Integral Trunc le entropy Integral: entropy Integral Trunc le entropy Integral
-- statement:
--   Truncated entropy integral ≤ full entropy integral (real-valued).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1435-L1441
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1435-L1441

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

theorem entropyIntegralTrunc_le_entropyIntegral
    {s : Set A} {D : ℝ} (hD : 0 < D) (K : ℕ)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤) :
    entropyIntegralTrunc s (D * 2^(-(K:ℤ))) D ≤ entropyIntegral s D := by sorry
