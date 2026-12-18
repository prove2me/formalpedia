-- Prove2me | Theorems.hex_75.hex_31.Thm_GlobalTheory_T_matrix_norm_invariant_unimodular
-- name    : GlobalTheory.T.matrix_norm_invariant_unimodular
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:58:45.32259+00:00
-- url     : https://prove2.me/theorems/75315a9f-542d-520b-8c80-b0a05444bd37
-- title:
--   T: matrix norm invariant unimodular
-- statement:
--   The T construction uses the matrix norm invariant unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormInvariantUnimodularStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormInvariantUnimodularStatement.lean#L7-L8

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormInvariantUnimodular
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_7b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormInvariantUnimodularStatement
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

theorem GlobalTheory.T.matrix_norm_invariant_unimodular : ∀ {C : Type} [NormedField C] [IsUltrametricDist C] {r : ℕ} (Q Q' N : Matrix (Fin r) (Fin r) C), Q' * Q = 1 → (∀ l k, ‖Q l k‖ ≤ 1) → (∀ l k, ‖Q' l k‖ ≤ 1) → ∀ i, matNorm (Q * N) i = matNorm N i := by sorry
