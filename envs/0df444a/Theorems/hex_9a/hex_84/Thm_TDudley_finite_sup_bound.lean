-- Prove2me | Theorems.hex_9a.hex_84.Thm_TDudley_finite_sup_bound
-- name    : TDudley.finite_sup_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:01.385933+00:00
-- url     : https://prove2.me/theorems/9a842d64-4a33-5821-8b4a-53c3539abf0f
-- title:
--   TDudley: finite sup bound
-- statement:
--   The TDudley construction uses the finite sup bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L750-L779
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L750-L779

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

theorem TDudley.finite_sup_bound
  {α : Type*}
  {A : Set α} (hA : A.Finite)
  (X : α → ℝ)
  (u v : α) (hu : u ∈ A) (hv : v ∈ A) :
  |X u - X v| ≤ ⨆ x ∈ A, ⨆ y ∈ A, |X x - X y| := by sorry
