-- Prove2me | Theorems.hex_98.hex_cb.Thm_GlobalTheory_AutomorphicL2Local_tsum_indicator_le
-- name    : GlobalTheory.AutomorphicL2Local.tsum_indicator_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:27:20.040006+00:00
-- url     : https://prove2.me/theorems/98cbe3d8-06a8-5d60-8faa-846624665c29
-- title:
--   Automorphic L2 Local: tsum indicator le
-- statement:
--   The Automorphic L2 Local construction uses the tsum indicator le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemLpLiftL2DiscreteQuotientOnCompact.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemLpLiftL2DiscreteQuotientOnCompact.lean#L9-L28

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLpLiftL2DiscreteQuotientOnCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.AutomorphicL2Local

theorem GlobalTheory.AutomorphicL2Local.tsum_indicator_le {G : Type*} [Group G] (Γ : Subgroup G) (C : Set G) (x : G) (a : ℝ≥0∞) :
    ∑' γ : Γ, C.indicator (fun _ => a) (γ * x) ≤ ({γ : Γ | (γ : G) ∈ C * C⁻¹}.encard : ℝ≥0∞) * a := by sorry
