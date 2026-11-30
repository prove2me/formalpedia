-- Prove2me | Theorems.hex_56.hex_87.Thm_GlobalTheory_T_matrix_conj_transpose_by_symmetric_taussky_zassenhaus
-- name    : GlobalTheory.T.matrix_conj_transpose_by_symmetric_taussky_zassenhaus
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T20:52:34.831235+00:00
-- url     : https://prove2.me/theorems/5687d8ed-c884-4799-b28a-b6f8f702a700
-- title:
--   T: matrix conj transpose by symmetric taussky zassenhaus
-- statement:
--   The T construction uses the matrix conj transpose by symmetric taussky zassenhaus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatrixConjTransposeBySymmetricTausskyZassenhausStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatrixConjTransposeBySymmetricTausskyZassenhausStatement.lean#L5-L6

import Mathlib
import Definitions.hex_f1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixConjTransposeBySymmetricTausskyZassenhaus
import Mathlib
import Definitions.hex_95.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixConjTransposeBySymmetricTausskyZassenhausStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matrix_conj_transpose_by_symmetric_taussky_zassenhaus : ∀ (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι k), ∃ P : Matrix ι ι k, IsUnit P ∧ P.transpose = P ∧ P * A = A.transpose * P := by sorry
