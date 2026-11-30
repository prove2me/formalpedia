-- Prove2me | Theorems.hex_4a.hex_48.Thm_GlobalTheory_HeckeFamilyMatrices_isCusp_SL2Z_toGL_smul
-- name    : GlobalTheory.HeckeFamilyMatrices.isCusp_SL2Z_toGL_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:06:39.822218+00:00
-- url     : https://prove2.me/theorems/4a4820b0-c317-5546-8ca3-ba1c589abd4f
-- title:
--   Hecke Family Matrices: is Cusp SL2 Z to GL smul
-- statement:
--   The Hecke Family Matrices construction uses the is Cusp SL2 Z to GL smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspidalAtAllCuspsSL2SlashIntMatrix.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspidalAtAllCuspsSL2SlashIntMatrix.lean#L19-L24

import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_03.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspidalAtAllCuspsSL2SlashIntMatrix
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.isCusp_SL2Z_toGL_smul (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) {c : OnePoint ℝ}
    (hc : IsCusp c 𝒮ℒ) : IsCusp (toGL M • c) 𝒮ℒ := by sorry
