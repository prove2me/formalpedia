-- Prove2me | Theorems.hex_76.hex_e5.Thm_GlobalTheory_HeckeFamilyMatrices_wOld_det
-- name    : GlobalTheory.HeckeFamilyMatrices.wOld_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:09:30.616471+00:00
-- url     : https://prove2.me/theorems/76e5d5b9-28f4-550a-9c12-ab8f61d27d58
-- title:
--   Hecke Family Matrices: w Old det
-- statement:
--   The Hecke Family Matrices construction uses the w Old det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformTraceToGammaOneEqHeckeUlLevelRaising.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OldformTraceToGammaOneEqHeckeUlLevelRaising.lean#L17-L18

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

theorem GlobalTheory.HeckeFamilyMatrices.wOld_det (N l : ℕ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) : (wOld N l a b).det = l := by sorry
