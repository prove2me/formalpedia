-- Prove2me | Theorems.hex_d4.hex_86.Thm_GlobalTheory_HeckeFamilyMatrices_cuspAll_slash_toGL
-- name    : GlobalTheory.HeckeFamilyMatrices.cuspAll_slash_toGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:41.784514+00:00
-- url     : https://prove2.me/theorems/d4863741-8482-5833-a1ed-56ca39ff4c0e
-- title:
--   Hecke Family Matrices: cusp All slash to GL
-- statement:
--   The Hecke Family Matrices construction uses the cusp All slash to GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspidalAtAllCuspsSL2SlashIntMatrix.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspidalAtAllCuspsSL2SlashIntMatrix.lean#L26-L31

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

theorem GlobalTheory.HeckeFamilyMatrices.cuspAll_slash_toGL : ∀ (k : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) (G : ℍ → ℂ), 0 < M.det →
    CuspAll k G → CuspAll k (G ∣[k] toGL M) := by sorry
