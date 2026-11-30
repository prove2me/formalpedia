-- Prove2me | Theorems.hex_9e.hex_82.Thm_GlobalTheory_HeckeFamilyMatrices_wSqOld_entry
-- name    : GlobalTheory.HeckeFamilyMatrices.wSqOld_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:09:48.922137+00:00
-- url     : https://prove2.me/theorems/9e82399c-7e0b-5b92-8ba6-14fba2a7f923
-- title:
--   Hecke Family Matrices: w Sq Old entry
-- statement:
--   The Hecke Family Matrices construction uses the w Sq Old entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformLevelRaisingSlashSlashNebentypus.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformLevelRaisingSlashSlashNebentypus.lean#L31-L35

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_a4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformLevelRaisingSlashSlashNebentypus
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

theorem GlobalTheory.HeckeFamilyMatrices.wSqOld_entry (N l : ℕ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) :
    ((mat (wSqOld N l a b h) 1 1 : ℤ) : ZMod N) = (b : ZMod N) := by sorry
