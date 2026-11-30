-- Prove2me | Theorems.hex_4e.hex_81.Thm_GlobalTheory_HeckeFamilyMatrices_wOld_mul_ulFam
-- name    : GlobalTheory.HeckeFamilyMatrices.wOld_mul_ulFam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:09:47.303257+00:00
-- url     : https://prove2.me/theorems/4e81de83-9ee3-5aaa-9631-f808ed3b029e
-- title:
--   Hecke Family Matrices: w Old mul ul Fam
-- statement:
--   The Hecke Family Matrices construction uses the w Old mul ul Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformTraceToGammaOneEqHeckeUlLevelRaising.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformTraceToGammaOneEqHeckeUlLevelRaising.lean#L11-L15

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_d0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformTraceToGammaOneEqHeckeUlLevelRaising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.wOld_mul_ulFam (N l : ℕ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) (j : ℕ) :
    wOld N l a b * !![1, (j : ℤ); 0, (l : ℤ)] = (l : ℤ) • mat (gaOld N l a b h j) := by sorry
