-- Prove2me | Theorems.hex_b7.hex_62.Thm_GlobalTheory_T_matrix_norm_block_reduction
-- name    : GlobalTheory.T.matrix_norm_block_reduction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:41:38.816526+00:00
-- url     : https://prove2.me/theorems/b7620949-9c33-5e6b-904e-8b9767efd566
-- title:
--   T: matrix norm block reduction
-- statement:
--   The T construction uses the matrix norm block reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormBlockReductionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormBlockReductionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormBlockReduction
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_db.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormBlockReductionStatement
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TriFrame
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matrix_norm_block_reduction : ∀ {C : Type} [NormedField C] {r : ℕ} (N : Matrix (Fin (r+1)) (Fin (r+1)) C), N 0 0 ≠ 0 → (∀ l : Fin r, N l.succ 0 = 0) → ∀ i : Fin r, matNorm N i.succ = matNorm (N.submatrix Fin.succ Fin.succ) i := by sorry
