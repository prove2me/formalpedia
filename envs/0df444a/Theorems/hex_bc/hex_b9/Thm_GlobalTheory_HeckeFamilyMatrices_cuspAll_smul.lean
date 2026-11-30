-- Prove2me | Theorems.hex_bc.hex_b9.Thm_GlobalTheory_HeckeFamilyMatrices_cuspAll_smul
-- name    : GlobalTheory.HeckeFamilyMatrices.cuspAll_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:57:42.285637+00:00
-- url     : https://prove2.me/theorems/bcb9b379-c24f-5f67-a691-763c5cec1c96
-- title:
--   Hecke Family Matrices: cusp All smul
-- statement:
--   The Hecke Family Matrices construction uses the cusp All smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashToGLSmul.lean#L150-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashToGLSmul.lean#L150-L153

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
open CongruenceSubgroup

theorem GlobalTheory.HeckeFamilyMatrices.cuspAll_smul {k : ℤ} {F : ℍ → ℂ} (c : ℂ) (hF : CuspAll k F) : CuspAll k (c • F) := by sorry
