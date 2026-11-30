-- Prove2me | Theorems.hex_6a.hex_15.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_lintegral_indicator_mul
-- name    : GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.lintegral_indicator_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:36.149427+00:00
-- url     : https://prove2.me/theorems/6a150d3c-2ccf-4335-a051-7e2a4d16206e
-- title:
--   Hyp: lintegral indicator mul
-- statement:
--   The Hyp construction uses the lintegral indicator mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L230-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L230-L237

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp

theorem GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.lintegral_indicator_mul (h : Hyp ν u L D Λ E S) {H : G → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ X in D, ∫⁻ g, E.indicator 1 (u (-X) * g) * H g ∂μ ∂ν = ∫⁻ g, weight ν u D E g * H g ∂μ := by sorry
