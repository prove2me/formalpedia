-- Prove2me | Theorems.hex_a8.hex_4d.Thm_metricEntropy_anti_eps_of_totallyBounded
-- name    : metricEntropy_anti_eps_of_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:18.321742+00:00
-- url     : https://prove2.me/theorems/a84dccee-075c-5bde-9f18-ae6b9032454b
-- title:
--   metric Entropy anti eps of totally Bounded: metric Entropy anti eps of totally Bounded
-- statement:
--   Metric entropy is anti-monotone in epsilon for totally bounded sets.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L113-L116
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L113-L116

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

theorem metricEntropy_anti_eps_of_totallyBounded {eps1 eps2 : ℝ} {s : Set A}
    (heps1 : 0 < eps1) (heps : eps1 ≤ eps2)
    (hs : TotallyBounded s) : metricEntropy eps2 s ≤ metricEntropy eps1 s := by sorry
