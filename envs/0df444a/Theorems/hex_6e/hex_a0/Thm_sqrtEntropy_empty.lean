-- Prove2me | Theorems.hex_6e.hex_a0.Thm_sqrtEntropy_empty
-- name    : sqrtEntropy_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:24.945675+00:00
-- url     : https://prove2.me/theorems/6ea0b7a7-bda4-5eb0-b97d-6e81a8794f9d
-- title:
--   sqrt Entropy empty: sqrt Entropy empty
-- statement:
--   Square root entropy of empty set is 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L158-L159
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L158-L159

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

theorem sqrtEntropy_empty (eps : ℝ) : sqrtEntropy eps (∅ : Set A) = 0 := by sorry
