-- Prove2me | Theorems.hex_d6.hex_f1.Thm_entropyIntegralENNRealTrunc_lt_top
-- name    : entropyIntegralENNRealTrunc_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:10.493743+00:00
-- url     : https://prove2.me/theorems/d6f1499d-07ea-5b52-80ae-f909c1f9e45a
-- title:
--   entropy Integral ENNReal Trunc lt top: entropy Integral ENNReal Trunc lt top
-- statement:
--   The truncated entropy integral is finite when δ > 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L607-L622
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L607-L622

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

theorem entropyIntegralENNRealTrunc_lt_top {s : Set A} {δ D : ℝ}
    (hδ : 0 < δ) (hs : TotallyBounded s) :
    entropyIntegralENNRealTrunc s δ D < ⊤ := by sorry
