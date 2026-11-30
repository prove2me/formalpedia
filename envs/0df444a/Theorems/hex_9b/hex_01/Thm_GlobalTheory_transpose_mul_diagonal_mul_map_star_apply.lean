-- Prove2me | Theorems.hex_9b.hex_01.Thm_GlobalTheory_transpose_mul_diagonal_mul_map_star_apply
-- name    : GlobalTheory.transpose_mul_diagonal_mul_map_star_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:44.068621+00:00
-- url     : https://prove2.me/theorems/9b01e559-ffa6-40aa-8297-8c4a00980513
-- title:
--   Global Theory: transpose mul diagonal mul map star apply
-- statement:
--   The Global Theory construction uses the transpose mul diagonal mul map star apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L421-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L421-L426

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

theorem GlobalTheory.transpose_mul_diagonal_mul_map_star_apply (j : n → ℂ) (g : Matrix n m ℂ) (k l : m) :
    (gᵀ * diagonal j * g.map star) k l = ∑ a, j a * (g a k * star (g a l)) := by sorry
