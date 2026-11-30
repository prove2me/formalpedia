-- Prove2me | Theorems.hex_9d.hex_39.Thm_iSup_entropyIntegralENNRealTrunc_eq
-- name    : iSup_entropyIntegralENNRealTrunc_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:10.568744+00:00
-- url     : https://prove2.me/theorems/9d3915c3-ba24-5173-a3d9-d62b6267c4b8
-- title:
--   i Sup entropy Integral ENNReal Trunc eq: i Sup entropy Integral ENNReal Trunc eq
-- statement:
--   The supremum of truncated ENNReal entropy integrals equals the full integral.
--       This follows from the fact that ⋃_K Ioc(δ_K, D] = Ioc(0, D] as K → ∞.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1336-L1406
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1336-L1406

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

theorem iSup_entropyIntegralENNRealTrunc_eq
    {s : Set A} {D : ℝ} (hD : 0 < D) :
    ⨆ K : ℕ, entropyIntegralENNRealTrunc s (D * 2^(-(K:ℤ))) D = entropyIntegralENNReal s D := by sorry
