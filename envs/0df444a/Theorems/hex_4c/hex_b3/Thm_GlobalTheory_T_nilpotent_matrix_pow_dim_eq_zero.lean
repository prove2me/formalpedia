-- Prove2me | Theorems.hex_4c.hex_b3.Thm_GlobalTheory_T_nilpotent_matrix_pow_dim_eq_zero
-- name    : GlobalTheory.T.nilpotent_matrix_pow_dim_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:22:25.311537+00:00
-- url     : https://prove2.me/theorems/4cb305b4-55c2-4172-97b6-d6374b9fba0e
-- title:
--   T: nilpotent matrix pow dim eq zero
-- statement:
--   The T construction uses the nilpotent matrix pow dim eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentMatrixPowDimEqZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentMatrixPowDimEqZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZero
import Mathlib
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nilpotent_matrix_pow_dim_eq_zero : ∀ (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ), IsNilpotent X → X ^ d = 0 := by sorry
