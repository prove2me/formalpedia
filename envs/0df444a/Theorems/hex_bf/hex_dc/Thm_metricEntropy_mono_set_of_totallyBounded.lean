-- Prove2me | Theorems.hex_bf.hex_dc.Thm_metricEntropy_mono_set_of_totallyBounded
-- name    : metricEntropy_mono_set_of_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:18.392469+00:00
-- url     : https://prove2.me/theorems/bfdc293b-75b8-5419-b728-21f379abbbea
-- title:
--   metric Entropy mono set of totally Bounded: metric Entropy mono set of totally Bounded
-- statement:
--   Metric entropy is monotone in the set for totally bounded supersets.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L140-L143
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L140-L143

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

theorem metricEntropy_mono_set_of_totallyBounded {eps : ℝ} {s t : Set A}
    (heps : 0 < eps) (h : s ⊆ t) (ht : TotallyBounded t) :
    metricEntropy eps s ≤ metricEntropy eps t := by sorry
