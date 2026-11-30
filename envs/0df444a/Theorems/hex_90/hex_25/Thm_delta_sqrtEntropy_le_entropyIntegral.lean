-- Prove2me | Theorems.hex_90.hex_25.Thm_delta_sqrtEntropy_le_entropyIntegral
-- name    : delta_sqrtEntropy_le_entropyIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:55:11.4537+00:00
-- url     : https://prove2.me/theorems/90259193-4490-5e56-9902-85803b545c4d
-- title:
--   delta sqrt Entropy le entropy Integral: delta sqrt Entropy le entropy Integral
-- statement:
--   For antitone f ≥ 0: δ·f(δ) ≤ ∫_0^δ f ≤ entropyIntegral. Key for dyadicRHS bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1444-L1487
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L1444-L1487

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

theorem delta_sqrtEntropy_le_entropyIntegral
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le_D : δ ≤ D)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤) :
    δ * sqrtEntropy δ s ≤ entropyIntegral s D := by sorry
