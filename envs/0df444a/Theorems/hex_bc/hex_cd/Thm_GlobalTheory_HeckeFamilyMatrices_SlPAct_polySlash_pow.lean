-- Prove2me | Theorems.hex_bc.hex_cd.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_polySlash_pow
-- name    : GlobalTheory.HeckeFamilyMatrices.SlPAct.polySlash_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:21.57714+00:00
-- url     : https://prove2.me/theorems/bccd7aa3-d575-5f62-ab00-0e9b5f49a870
-- title:
--   Sl PAct: poly Slash pow
-- statement:
--   The Sl PAct construction uses the poly Slash pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionProperties.lean#L99-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionProperties.lean#L99-L106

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

theorem GlobalTheory.HeckeFamilyMatrices.SlPAct.polySlash_pow (g : Matrix (Fin 2) (Fin 2) ℤ) {u : ℂ[X]} (hu : u ∈ degreeLT ℂ 2) (a : ℕ) :
    slP a g (u ^ a) = slP 1 g u ^ a := by sorry
