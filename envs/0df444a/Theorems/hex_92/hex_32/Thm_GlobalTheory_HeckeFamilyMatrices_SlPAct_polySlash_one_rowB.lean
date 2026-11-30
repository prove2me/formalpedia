-- Prove2me | Theorems.hex_92.hex_32.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_polySlash_one_rowB
-- name    : GlobalTheory.HeckeFamilyMatrices.SlPAct.polySlash_one_rowB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:20.844124+00:00
-- url     : https://prove2.me/theorems/9232943e-83e4-54c9-bcf2-be57506282b0
-- title:
--   Sl PAct: poly Slash one row B
-- statement:
--   The Sl PAct construction uses the poly Slash one row B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionProperties.lean#L129-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionProperties.lean#L129-L134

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

theorem GlobalTheory.HeckeFamilyMatrices.SlPAct.polySlash_one_rowB (g h : Matrix (Fin 2) (Fin 2) ℤ) : slP 1 h (rowB g) = rowB (g * h) := by sorry
