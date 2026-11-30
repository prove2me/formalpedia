-- Prove2me | Theorems.hex_62.hex_54.Thm_GlobalTheory_abs_log_norm_det_gram_exp_submatrix_le
-- name    : GlobalTheory.abs_log_norm_det_gram_exp_submatrix_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:49.085441+00:00
-- url     : https://prove2.me/theorems/62546aa6-8d41-4327-a161-7ee7caa16825
-- title:
--   Global Theory: abs log norm det gram exp submatrix le
-- statement:
--   The Global Theory construction uses the abs log norm det gram exp submatrix le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L520-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L520-L560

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

theorem GlobalTheory.abs_log_norm_det_gram_exp_submatrix_le {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {u : Matrix n n ℂ} (hu0 : ∀ k, u k k = 0) {ρ : ℝ} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ 1 / 10)
    {e : m → n} (he : Function.Injective e) :
    (((exp u)ᵀ * diagonal j * (exp u).map star).submatrix e e).det ≠ 0 ∧
      |Real.log ‖(((exp u)ᵀ * diagonal j * (exp u).map star).submatrix e e).det‖| ≤
        5.7 * Fintype.card m * ρ ^ 2 := by sorry
