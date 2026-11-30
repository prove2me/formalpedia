-- Prove2me | Theorems.hex_be.hex_38.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_rowB_mem
-- name    : GlobalTheory.HeckeFamilyMatrices.SlPAct.rowB_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:04:23.05453+00:00
-- url     : https://prove2.me/theorems/be38783c-785e-5277-a0cd-8e1761d5afe4
-- title:
--   Sl PAct: row B mem
-- statement:
--   The Sl PAct construction uses the row B mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionProperties.lean#L109-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionProperties.lean#L109-L109

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.SlPAct

theorem GlobalTheory.HeckeFamilyMatrices.SlPAct.rowB_mem (g : Matrix (Fin 2) (Fin 2) ℤ) : rowB g ∈ degreeLT ℂ 2 := by sorry
