-- Prove2me | Theorems.hex_d6.hex_00.Thm_TDudley_integrable_pairwise_sup_of_subGaussian
-- name    : TDudley.integrable_pairwise_sup_of_subGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:12.792568+00:00
-- url     : https://prove2.me/theorems/d600a330-06bf-5512-bcc7-4ed44032ba8a
-- title:
--   TDudley: integrable pairwise sup of sub Gaussian
-- statement:
--   Finite pairwise suprema of sub-Gaussian increments are integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1643-L1687
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1643-L1687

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

theorem TDudley.integrable_pairwise_sup_of_subGaussian
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ}
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  {V : Set α} (hV_fin : V.Finite) (hV_subset : V ⊆ T) (hV_nonempty : V.Nonempty) :
  Integrable (fun ω => ⨆ u ∈ V, ⨆ v ∈ V, |X ω u - X ω v|) P := by sorry
