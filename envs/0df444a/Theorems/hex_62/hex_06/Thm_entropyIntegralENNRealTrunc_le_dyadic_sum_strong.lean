-- Prove2me | Theorems.hex_62.hex_06.Thm_entropyIntegralENNRealTrunc_le_dyadic_sum_strong
-- name    : entropyIntegralENNRealTrunc_le_dyadic_sum_strong
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:55.373128+00:00
-- url     : https://prove2.me/theorems/62067908-edc1-5f98-b956-47d8a4493491
-- title:
--   entropy Integral ENNReal Trunc le dyadic sum strong: entropy Integral ENNReal Trunc le dyadic sum strong
-- statement:
--   Strong dyadic bound for the **truncated** ENNReal entropy integral.
--
--       Let δ_K := D * 2^{-K}. Then for K ≥ 1 and D > 0:
--           ∫_{(δ_K, D]} f(ε)dε  ≤  dyadicRHS_ENNReal s D K.
--
--       This statement is always true with no finiteness assumptions,
--       because the truncated integral is automatically finite.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L790-L905
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L790-L905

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

theorem entropyIntegralENNRealTrunc_le_dyadic_sum_strong
    (s : Set A) (hs : TotallyBounded s) :
    ∀ (K : ℕ), 1 ≤ K →
      ∀ (D : ℝ), 0 < D →
        let δ := D * (2 : ℝ)^(-(K : ℤ))
        entropyIntegralENNRealTrunc s δ D ≤ dyadicRHS_ENNReal s D K := by sorry
