-- Prove2me | Theorems.hex_c4.hex_45.Thm_metricEntropy_mono_set
-- name    : metricEntropy_mono_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:06.033355+00:00
-- url     : https://prove2.me/theorems/c4453f31-273d-5ab1-966b-4e63d8ead688
-- title:
--   metric Entropy mono set: metric Entropy mono set
-- statement:
--   Metric entropy is monotone in the set: larger set means larger entropy.
--       Note: This version assumes the superset has finite covering number.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L120-L137
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L120-L137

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

theorem metricEntropy_mono_set {eps : ℝ} {s t : Set A}
    (h : s ⊆ t) (hfin : coveringNumber eps t < ⊤) : metricEntropy eps s ≤ metricEntropy eps t := by sorry
