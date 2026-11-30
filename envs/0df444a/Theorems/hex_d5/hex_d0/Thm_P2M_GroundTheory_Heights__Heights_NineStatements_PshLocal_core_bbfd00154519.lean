-- Prove2me | Theorems.hex_d5.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_core_bbfd00154519
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_core_bbfd00154519
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:47:46.140127+00:00
-- url     : https://prove2.me/theorems/d5d0f567-79f8-556d-acc0-d945dbbcef6c
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Psh Local core bbfd00154519: P2 M Ground Theory Heights  Heights Nine Statements Psh Local core bbfd00154519
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Psh Local core bbfd00154519 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Psh Local core bbfd00154519 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PPshLocal.lean#L38-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PPshLocal.lean#L38-L129

import Mathlib
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_ca.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StPshLocal
import Definitions.hex_f8.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPshLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology Set Real
noncomputable section
variable {D : ℕ} {U : Set (Fin D → ℂ)} {φ : (Fin D → ℂ) → ℝ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_core_bbfd00154519 (hU : IsOpen U)
    (hloc : ∀ p ∈ U, ∃ W : Set (Fin D → ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ IsPsh W φ)
    (z w : Fin D → ℂ) (hD : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → z + ζ • w ∈ U) {c : ℝ}
    (hc : ∀ θ : ℝ, c ≤ φ (z + circleMap 0 1 θ • w)) :
    IntervalIntegrable (fun θ => φ (z + circleMap 0 1 θ • w)) volume 0 (2 * π) ∧
      φ z ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, φ (z + circleMap 0 1 θ • w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«PshLocal».«core» := P2M_GroundTheory_Heights__Heights_NineStatements_PshLocal_core_bbfd00154519
