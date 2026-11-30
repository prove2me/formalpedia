-- Prove2me | Theorems.hex_6c.hex_72.Thm_GlobalTheory_T_matrix_eq_aeval_of_commute_of_charpoly_separable
-- name    : GlobalTheory.T.matrix_eq_aeval_of_commute_of_charpoly_separable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:35:30.235804+00:00
-- url     : https://prove2.me/theorems/6c72ec24-0058-46d3-ae59-1dcdec62bf03
-- title:
--   T: matrix eq aeval of commute of charpoly separable
-- statement:
--   The T construction uses the matrix eq aeval of commute of charpoly separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixEqAevalOfCommuteStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixEqAevalOfCommuteStatement.lean#L5-L6

import Mathlib
import Definitions.hex_cc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommute
import Mathlib
import Definitions.hex_0e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommuteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matrix_eq_aeval_of_commute_of_charpoly_separable : ∀ {k : Type} [Field k] (n : ℕ) (N X : Matrix (Fin n) (Fin n) k), N.charpoly.Separable → Commute X N → ∃ q : Polynomial k, X = Polynomial.aeval N q := by sorry
