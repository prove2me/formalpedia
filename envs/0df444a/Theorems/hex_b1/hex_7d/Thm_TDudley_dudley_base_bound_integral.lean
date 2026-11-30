-- Prove2me | Theorems.hex_b1.hex_7d.Thm_TDudley_dudley_base_bound_integral
-- name    : TDudley.dudley_base_bound_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:25.842272+00:00
-- url     : https://prove2.me/theorems/b17d570c-18e7-51f7-a8b4-60db135bfbdc
-- title:
--   TDudley: dudley base bound integral
-- statement:
--   The TDudley construction uses the dudley base bound integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1364-L1403
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1364-L1403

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

theorem TDudley.dudley_base_bound_integral
  {α : Type*} [PseudoMetricSpace α]
  {T : Set α}
  {D : ℝ} (hD : 0 < D)
  (h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ IsSubsetENet T u ε) :
  2 * D * Real.sqrt (Real.log (subsetENetCard T (D / 2))) ≤
  8 * ∫ x in Set.Icc (D / 4) (D / 2), Real.sqrt (Real.log (subsetENetCard T x)) := by sorry
