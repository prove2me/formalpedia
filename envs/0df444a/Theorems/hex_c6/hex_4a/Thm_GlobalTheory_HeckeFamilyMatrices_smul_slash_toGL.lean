-- Prove2me | Theorems.hex_c6.hex_4a.Thm_GlobalTheory_HeckeFamilyMatrices_smul_slash_toGL
-- name    : GlobalTheory.HeckeFamilyMatrices.smul_slash_toGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:55:34.617849+00:00
-- url     : https://prove2.me/theorems/c64a7553-1c58-5162-b76e-6dbbbc442e40
-- title:
--   Hecke Family Matrices: smul slash to GL
-- statement:
--   The Hecke Family Matrices construction uses the smul slash to GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashToGLSmul.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashToGLSmul.lean#L95-L97

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.smul_slash_toGL (k : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) (c : ℂ) (G : ℍ → ℂ) :
    (c • G) ∣[k] toGL M = c • (G ∣[k] toGL M) := by sorry
