-- Prove2me | Theorems.hex_c3.hex_a6.Thm_P2M_GlobalTheory_T_GL_upperTriangular_eq_diagonal_mul_unitriangular__a667f8518494
-- name    : P2M_GlobalTheory_T_GL_upperTriangular_eq_diagonal_mul_unitriangular__a667f8518494
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:30:54.833805+00:00
-- url     : https://prove2.me/theorems/c3a6ef7c-131d-42f0-9a32-d663c3dbb701
-- title:
--   P2 M Global Theory T GL upper Triangular eq diagonal mul unitriangular  a667f8518494: P2 M Global Theory T GL upper Triangular eq diagonal mul unitriangular  a667f8518494
-- statement:
--   The P2 M Global Theory T GL upper Triangular eq diagonal mul unitriangular  a667f8518494 construction uses the P2 M Global Theory T GL upper Triangular eq diagonal mul unitriangular  a667f8518494 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GLUpperTriangularEqDiagonalMulUnitriangularStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GLUpperTriangularEqDiagonalMulUnitriangularStatement.lean#L5-L6

import Mathlib
import Definitions.hex_41.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GLUpperTriangularEqDiagonalMulUnitriangular
import Definitions.hex_f9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GLUpperTriangularEqDiagonalMulUnitriangularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_GL_upperTriangular_eq_diagonal_mul_unitriangular__a667f8518494 : ∀ (n : ℕ) (B : GL (Fin n) ℂ), B.val.BlockTriangular id → ∃ D U : GL (Fin n) ℂ, B = D * U ∧ D.val.IsDiag ∧ (∀ i, D.val i i = B.val i i) ∧ U.val.BlockTriangular id ∧ ∀ i, U.val i i = 1 := by sorry

alias «GlobalTheory».«T».«GL_upperTriangular_eq_diagonal_mul_unitriangular'» := P2M_GlobalTheory_T_GL_upperTriangular_eq_diagonal_mul_unitriangular__a667f8518494
