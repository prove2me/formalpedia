-- Prove2me | Theorems.hex_b0.hex_c6.Thm_GlobalTheory_HeckeFamilyMatrices_SemisimpleLevelOne_lev_one
-- name    : GlobalTheory.HeckeFamilyMatrices.SemisimpleLevelOne.lev_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T17:35:29.09613+00:00
-- url     : https://prove2.me/theorems/b0c6db30-181b-58c9-9fe7-1e9727aa461a
-- title:
--   Semisimple Level One: lev one
-- statement:
--   The Semisimple Level One construction uses the lev one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTqSemisimpleCuspFormsGamma1.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTqSemisimpleCuspFormsGamma1.lean#L13-L17

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_65.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitSemisimpleCuspFormsStatement
import Definitions.hex_83.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.SemisimpleLevelOne

theorem GlobalTheory.HeckeFamilyMatrices.SemisimpleLevelOne.lev_one (N : ℕ) : GlobalTheory.Hk.lev N 1 = CongruenceSubgroup.Gamma1 N := by sorry
