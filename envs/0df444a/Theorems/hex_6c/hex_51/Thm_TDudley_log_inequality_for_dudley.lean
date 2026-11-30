-- Prove2me | Theorems.hex_6c.hex_51.Thm_TDudley_log_inequality_for_dudley
-- name    : TDudley.log_inequality_for_dudley
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:21.968958+00:00
-- url     : https://prove2.me/theorems/6c51778e-00b9-56f6-9597-e89dbb4ad7eb
-- title:
--   TDudley: log inequality for dudley
-- statement:
--   The TDudley construction uses the log inequality for dudley property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1282-L1285
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1282-L1285

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley

theorem TDudley.log_inequality_for_dudley (N : ℕ) (hN : 2 ≤ N) :
  Real.sqrt (2 * Real.log (2 * N)) ≤ 2 * Real.sqrt (Real.log N) := by sorry
