-- Prove2me | Theorems.hex_d2.hex_e5.Thm_sqrtEntropy_anti_eps
-- name    : sqrtEntropy_anti_eps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:09.035628+00:00
-- url     : https://prove2.me/theorems/d2e50d63-3900-59c2-ab55-24fc2f0df5f4
-- title:
--   sqrt Entropy anti eps: sqrt Entropy anti eps
-- statement:
--   Square root entropy is anti-monotone in epsilon (requires finite covering number).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L162-L165
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L162-L165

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

theorem sqrtEntropy_anti_eps {eps1 eps2 : ℝ} {s : Set A}
    (heps : eps1 ≤ eps2) (hfin1 : coveringNumber eps1 s < ⊤) :
    sqrtEntropy eps2 s ≤ sqrtEntropy eps1 s := by sorry
