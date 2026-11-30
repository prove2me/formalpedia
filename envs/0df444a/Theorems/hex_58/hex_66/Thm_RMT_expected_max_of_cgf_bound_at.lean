-- Prove2me | Theorems.hex_58.hex_66.Thm_RMT_expected_max_of_cgf_bound_at
-- name    : RMT.expected_max_of_cgf_bound_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:18.009744+00:00
-- url     : https://prove2.me/theorems/5866c4d3-9852-530e-941d-4f2825f60596
-- title:
--   RMT: expected max of cgf bound at
-- statement:
--   The RMT construction uses the expected max of cgf bound at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3953-L4025
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3953-L4025

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]

theorem RMT.expected_max_of_cgf_bound_at {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} {s : Finset ι} (hs : s.Nonempty) (hs_card : 2 ≤ s.card)
    {l a : ℝ} (hl : 0 < l)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_int_basic : ∀ i ∈ s, Integrable (X i) μ)
    (hX_cgf : ∀ i ∈ s, cgf (X i) μ l ≤ a)
    (hX_int_exp : ∀ i ∈ s, Integrable (fun ω => exp (l * X i ω)) μ) :
    ∫ ω, s.sup' hs (fun i => X i ω) ∂μ ≤ (1 / l) * (log s.card + a) := by sorry
