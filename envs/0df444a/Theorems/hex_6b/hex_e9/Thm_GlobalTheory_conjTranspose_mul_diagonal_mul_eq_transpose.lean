-- Prove2me | Theorems.hex_6b.hex_e9.Thm_GlobalTheory_conjTranspose_mul_diagonal_mul_eq_transpose
-- name    : GlobalTheory.conjTranspose_mul_diagonal_mul_eq_transpose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:18:09.730356+00:00
-- url     : https://prove2.me/theorems/6be952c9-bf20-4981-b7a6-66e793920563
-- title:
--   Global Theory: conj Transpose mul diagonal mul eq transpose
-- statement:
--   The Global Theory construction uses the conj Transpose mul diagonal mul eq transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L430-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L430-L433

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
open NormedSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [Fintype m] [DecidableEq m]

theorem GlobalTheory.conjTranspose_mul_diagonal_mul_eq_transpose (j : n → ℂ) (g : Matrix n m ℂ) :
    gᴴ * diagonal j * g = (gᵀ * diagonal j * g.map star)ᵀ := by sorry
