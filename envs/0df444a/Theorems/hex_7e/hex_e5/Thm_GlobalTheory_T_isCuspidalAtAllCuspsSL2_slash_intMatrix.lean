-- Prove2me | Theorems.hex_7e.hex_e5.Thm_GlobalTheory_T_isCuspidalAtAllCuspsSL2_slash_intMatrix
-- name    : GlobalTheory.T.isCuspidalAtAllCuspsSL2_slash_intMatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:17:53.094706+00:00
-- url     : https://prove2.me/theorems/7ee51b56-738e-5e6b-8e7e-f02c6f1b601a
-- title:
--   T: is Cuspidal At All Cusps SL2 slash int Matrix
-- statement:
--   The T construction uses the is Cuspidal At All Cusps SL2 slash int Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspidalAtAllCuspsSL2SlashIntMatrixStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspidalAtAllCuspsSL2SlashIntMatrixStatement.lean#L7-L8

import Mathlib
import Definitions.hex_03.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspidalAtAllCuspsSL2SlashIntMatrix
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_f8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspidalAtAllCuspsSL2SlashIntMatrixStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCuspidalAtAllCuspsSL2_slash_intMatrix : ∀ (k : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) (G : ℍ → ℂ), 0 < M.det → CuspAll k G → CuspAll k (G ∣[k] toGL M) := by sorry
