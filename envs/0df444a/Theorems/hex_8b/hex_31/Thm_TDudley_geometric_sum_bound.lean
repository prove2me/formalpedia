-- Prove2me | Theorems.hex_8b.hex_31.Thm_TDudley_geometric_sum_bound
-- name    : TDudley.geometric_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:06:03.951796+00:00
-- url     : https://prove2.me/theorems/8b316b4a-713d-53c5-a535-dc94a1fd8422
-- title:
--   TDudley: geometric sum bound
-- statement:
--   The TDudley construction uses the geometric sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L277-L300
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L277-L300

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

theorem TDudley.geometric_sum_bound
  {f : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
  (hf : AntitoneOn f (Set.Icc 0 D))
  (L : ℕ) :
  ∑ k ∈ Finset.range L, (D * 2 ^ (-(k : ℤ)) - D * 2 ^ (-(k + 1 : ℤ))) * f (D * 2 ^ (-(k + 1 : ℤ))) ≤
  2 * ∫ x in (D * 2 ^ (-(L + 1 : ℤ)))..(D * 2 ^ (-1 : ℤ)), f x := by sorry
