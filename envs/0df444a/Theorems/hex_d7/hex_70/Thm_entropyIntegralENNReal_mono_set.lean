-- Prove2me | Theorems.hex_d7.hex_70.Thm_entropyIntegralENNReal_mono_set
-- name    : entropyIntegralENNReal_mono_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:15.582973+00:00
-- url     : https://prove2.me/theorems/d770b598-88ab-559d-a4c5-9ed1de59be0e
-- title:
--   entropy Integral ENNReal mono set: entropy Integral ENNReal mono set
-- statement:
--   Entropy integral ENNReal is monotone in the set.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L458-L465
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L458-L465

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

theorem entropyIntegralENNReal_mono_set {s₁ s₂ : Set A} {D : ℝ}
    (hsub : s₁ ⊆ s₂)
    (hfin : ∀ eps, 0 < eps → eps ≤ D → coveringNumber eps s₂ < ⊤) :
    entropyIntegralENNReal s₁ D ≤ entropyIntegralENNReal s₂ D := by sorry
