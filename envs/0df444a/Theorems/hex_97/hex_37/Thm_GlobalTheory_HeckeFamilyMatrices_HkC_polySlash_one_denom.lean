-- Prove2me | Theorems.hex_97.hex_37.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_one_denom
-- name    : GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_one_denom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:08.292533+00:00
-- url     : https://prove2.me/theorems/973780de-1311-5938-917e-7ce015126ce5
-- title:
--   Hk C: poly Slash one denom
-- statement:
--   The Hk C construction uses the poly Slash one denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L79-L86

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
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
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC

theorem GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_one_denom (g h : Matrix (Fin 2) (Fin 2) ℤ) : slP 1 h (lB g) = lB (g * h) := by sorry
