-- Prove2me | Theorems.hex_83.hex_b1.Thm_GlobalTheory_matrix_pow_dim_eq_zero_of_isNilpotent
-- name    : GlobalTheory.matrix_pow_dim_eq_zero_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:33:30.899725+00:00
-- url     : https://prove2.me/theorems/83b10d2f-3ae2-5c07-91cd-506526c19f5b
-- title:
--   Global Theory: matrix pow dim eq zero of is Nilpotent
-- statement:
--   The Global Theory construction uses the matrix pow dim eq zero of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentMatrixPowDimEqZero.lean#L5-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentMatrixPowDimEqZero.lean#L5-L13

import Mathlib
import Definitions.hex_a8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.matrix_pow_dim_eq_zero_of_isNilpotent :
    ∀ (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ), IsNilpotent X → X ^ d = 0 := by sorry
