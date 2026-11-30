-- Prove2me | Theorems.hex_c6.hex_20.Thm_GlobalTheory_SlashUpperTriangularMatrices_dia_iff
-- name    : GlobalTheory.SlashUpperTriangularMatrices.dia_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:58.435245+00:00
-- url     : https://prove2.me/theorems/c620d1b9-df42-5989-98d1-a48ef53c3df6
-- title:
--   Slash Upper Triangular Matrices: dia iff
-- statement:
--   The Slash Upper Triangular Matrices construction uses the dia iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit.lean#L89-L90

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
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
noncomputable section
open GlobalTheory GlobalTheory.SlashUpperTriangularMatrices

theorem GlobalTheory.SlashUpperTriangularMatrices.dia_iff (N l : ℕ) (d : ℤ) (σ : SL(2, ℤ)) : IsDiam N l (d : ZMod N) σ ↔ GlobalTheory.Hk.IsDia N l d σ := by sorry
