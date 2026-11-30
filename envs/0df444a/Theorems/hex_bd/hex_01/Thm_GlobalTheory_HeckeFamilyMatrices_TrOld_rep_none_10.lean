-- Prove2me | Theorems.hex_bd.hex_01.Thm_GlobalTheory_HeckeFamilyMatrices_TrOld_rep_none_10
-- name    : GlobalTheory.HeckeFamilyMatrices.TrOld.rep_none_10
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:22.408457+00:00
-- url     : https://prove2.me/theorems/bd016905-f26c-5c27-ab02-f3b68dd8a98c
-- title:
--   Tr Old: rep none 10
-- statement:
--   The Tr Old construction uses the rep none 10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusOldformTraceToGammaZero.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusOldformTraceToGammaZero.lean#L35-L35

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.TrOld
variable {N l : ℕ} {a b : ℤ} {h : (l : ℤ) * b - N * a = 1}

theorem GlobalTheory.HeckeFamilyMatrices.TrOld.rep_none_10 : mat (rep N l a b h none) 1 0 = 0 := by sorry
