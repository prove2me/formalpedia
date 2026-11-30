-- Prove2me | Theorems.hex_66.hex_2b.Thm_entropyIntegral_mono_D
-- name    : entropyIntegral_mono_D
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:40.914491+00:00
-- url     : https://prove2.me/theorems/662bea5a-0179-5772-b563-8b9a7ad910e3
-- title:
--   entropy Integral mono D: entropy Integral mono D
-- statement:
--   Entropy integral is monotone in D (with finiteness assumptions).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L499-L507
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L499-L507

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

theorem entropyIntegral_mono_D {s : Set A} {D₁ D₂ : ℝ}
    (hD : D₁ ≤ D₂)
    (hfinite₂ : entropyIntegralENNReal s D₂ ≠ ⊤) :
    entropyIntegral s D₁ ≤ entropyIntegral s D₂ := by sorry
