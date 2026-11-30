-- Prove2me | Theorems.hex_da.hex_2a.Thm_dyadicRHS_le_four_times_entropyIntegral
-- name    : dyadicRHS_le_four_times_entropyIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:08.322769+00:00
-- url     : https://prove2.me/theorems/da2a7ca0-080c-5843-b877-8b584fc1697e
-- title:
--   dyadic RHS le four times entropy Integral: dyadic RHS le four times entropy Integral
-- statement:
--   dyadicRHS ≤ 4 · entropyIntegral. Combines dyadic bound with integral monotonicity.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1490-L1514
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1490-L1514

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

theorem dyadicRHS_le_four_times_entropyIntegral
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D)
    {K : ℕ} (hK : 1 ≤ K)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤) :
    dyadicRHS_real s D K ≤ 4 * entropyIntegral s D := by sorry
