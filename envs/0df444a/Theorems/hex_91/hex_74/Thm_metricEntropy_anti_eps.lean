-- Prove2me | Theorems.hex_91.hex_74.Thm_metricEntropy_anti_eps
-- name    : metricEntropy_anti_eps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:05.715893+00:00
-- url     : https://prove2.me/theorems/917499b6-8848-5a38-a1a5-0bfec5b8e49f
-- title:
--   metric Entropy anti eps: metric Entropy anti eps
-- statement:
--   Metric entropy is anti-monotone in ε. Requires `coveringNumber eps1 s < ⊤`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L92-L110
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L92-L110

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

theorem metricEntropy_anti_eps {eps1 eps2 : ℝ} {s : Set A}
    (heps : eps1 ≤ eps2)
    (hfin1 : coveringNumber eps1 s < ⊤) : metricEntropy eps2 s ≤ metricEntropy eps1 s := by sorry
