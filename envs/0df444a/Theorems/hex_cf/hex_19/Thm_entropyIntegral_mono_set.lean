-- Prove2me | Theorems.hex_cf.hex_19.Thm_entropyIntegral_mono_set
-- name    : entropyIntegral_mono_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:41.426262+00:00
-- url     : https://prove2.me/theorems/cf19c3ca-2928-5964-9fce-effb2f757a96
-- title:
--   entropy Integral mono set: entropy Integral mono set
-- statement:
--   Entropy integral is monotone in the set (with finiteness assumptions).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L510-L519
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L510-L519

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

theorem entropyIntegral_mono_set {s₁ s₂ : Set A} {D : ℝ}
    (hsub : s₁ ⊆ s₂)
    (hfin : ∀ eps, 0 < eps → eps ≤ D → coveringNumber eps s₂ < ⊤)
    (hfinite₂ : entropyIntegralENNReal s₂ D ≠ ⊤) :
    entropyIntegral s₁ D ≤ entropyIntegral s₂ D := by sorry
