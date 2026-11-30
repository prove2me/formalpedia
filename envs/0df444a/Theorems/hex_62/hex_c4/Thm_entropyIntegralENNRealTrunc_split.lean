-- Prove2me | Theorems.hex_62.hex_c4.Thm_entropyIntegralENNRealTrunc_split
-- name    : entropyIntegralENNRealTrunc_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:46.555222+00:00
-- url     : https://prove2.me/theorems/62c494e5-ac76-5e3c-9dd4-ae73cba5322d
-- title:
--   entropy Integral ENNReal Trunc split: entropy Integral ENNReal Trunc split
-- statement:
--   Splitting lemma for truncated integrals: (δ, D] = (δ, c] ∪ (c, D] when δ ≤ c ≤ D.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L698-L706
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L698-L706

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

theorem entropyIntegralENNRealTrunc_split {s : Set A} {δ c D : ℝ}
    (hδc : δ ≤ c) (hcD : c ≤ D) :
    entropyIntegralENNRealTrunc s δ D =
      entropyIntegralENNRealTrunc s δ c + entropyIntegralENNRealTrunc s c D := by sorry
