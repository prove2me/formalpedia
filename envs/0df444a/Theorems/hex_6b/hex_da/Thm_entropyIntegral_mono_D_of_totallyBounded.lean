-- Prove2me | Theorems.hex_6b.hex_da.Thm_entropyIntegral_mono_D_of_totallyBounded
-- name    : entropyIntegral_mono_D_of_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:08:15.985416+00:00
-- url     : https://prove2.me/theorems/6bda2ed2-31a0-4751-93ea-d406604a99ee
-- title:
--   entropy Integral mono D of totally Bounded: entropy Integral mono D of totally Bounded
-- statement:
--   Entropy integral is monotone in D for totally bounded sets (with finiteness).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L531-L535
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L531-L535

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

theorem entropyIntegral_mono_D_of_totallyBounded {s : Set A} {D₁ D₂ : ℝ}
    (hD : D₁ ≤ D₂)
    (hfinite₂ : entropyIntegralENNReal s D₂ ≠ ⊤) :
    entropyIntegral s D₁ ≤ entropyIntegral s D₂ := by sorry
