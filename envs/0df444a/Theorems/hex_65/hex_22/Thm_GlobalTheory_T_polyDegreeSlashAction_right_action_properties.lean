-- Prove2me | Theorems.hex_65.hex_22.Thm_GlobalTheory_T_polyDegreeSlashAction_right_action_properties
-- name    : GlobalTheory.T.polyDegreeSlashAction_right_action_properties
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:10:57.910497+00:00
-- url     : https://prove2.me/theorems/6522d0b8-8baf-5535-9a0e-738b5436350b
-- title:
--   T: poly Degree Slash Action right action properties
-- statement:
--   The T construction uses the poly Degree Slash Action right action properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionPropertiesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionPropertiesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionProperties
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_d8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polyDegreeSlashAction_right_action_properties : ∀ (w : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]), p ∈ degreeLT ℂ (w + 1) → slP w g p ∈ degreeLT ℂ (w + 1) ∧ slP w (g * h) p = slP w h (slP w g p) ∧ slP w 1 p = p ∧ (slP w g p).map (starRingEnd ℂ) = slP w g (p.map (starRingEnd ℂ)) := by sorry
