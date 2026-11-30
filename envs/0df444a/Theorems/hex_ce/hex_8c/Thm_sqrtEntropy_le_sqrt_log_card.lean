-- Prove2me | Theorems.hex_ce.hex_8c.Thm_sqrtEntropy_le_sqrt_log_card
-- name    : sqrtEntropy_le_sqrt_log_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:33.103678+00:00
-- url     : https://prove2.me/theorems/ce8cb7b8-0105-5844-8750-cbc8e17a4cd6
-- title:
--   sqrt Entropy le sqrt log card: sqrt Entropy le sqrt log card
-- statement:
--   For any ε-net, √(log |net|) ≥ sqrtEntropy(ε, s).
--       Since coveringNumber ≤ |net|, we have √(log coveringNumber) ≤ √(log |net|).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L210-L251
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L210-L251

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

theorem sqrtEntropy_le_sqrt_log_card {eps : ℝ} {s : Set A} {t : Finset A}
    (heps : 0 < eps) (hs : TotallyBounded s) (hnet : IsENet t eps s) :
    sqrtEntropy eps s ≤ Real.sqrt (Real.log t.card) := by sorry
