-- Prove2me | Theorems.hex_5f.hex_68.Thm_GlobalTheory_tqFam_cosets_distinct
-- name    : GlobalTheory.tqFam_cosets_distinct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:11:27.441365+00:00
-- url     : https://prove2.me/theorems/5f688bc6-f599-43ed-a7e0-b48c9ed50b5a
-- title:
--   Global Theory: tq Fam cosets distinct
-- statement:
--   The Global Theory construction uses the tq Fam cosets distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTqRepresentativesCosetsDistinct.lean#L10-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTqRepresentativesCosetsDistinct.lean#L10-L50

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_10.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesCosetsDistinct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm
open GlobalTheory.HeckeFamilyMatrices
open GlobalTheory

theorem GlobalTheory.tqFam_cosets_distinct : ∀ (q : ℕ) (σ g : SL(2, ℤ)) (i i' : Fin (q + 1)), q.Prime →
    tqFam q σ i = mat g * tqFam q σ i' → i = i' := by sorry
