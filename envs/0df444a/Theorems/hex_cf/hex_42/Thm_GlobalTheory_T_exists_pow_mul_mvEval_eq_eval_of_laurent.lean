-- Prove2me | Theorems.hex_cf.hex_42.Thm_GlobalTheory_T_exists_pow_mul_mvEval_eq_eval_of_laurent
-- name    : GlobalTheory.T.exists_pow_mul_mvEval_eq_eval_of_laurent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:09:15.641812+00:00
-- url     : https://prove2.me/theorems/cf42d014-6d7c-43cf-a6fd-4e8a1a99fde0
-- title:
--   T: exists pow mul mv Eval eq eval of laurent
-- statement:
--   The T construction uses the exists pow mul mv Eval eq eval of laurent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LaurentPolyEvalOfLaurentStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LaurentPolyEvalOfLaurentStatement.lean#L5-L6

import Mathlib
import Definitions.hex_45.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentPolyEvalOfLaurent
import Definitions.hex_16.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentPolyEvalOfLaurentStatement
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

theorem GlobalTheory.T.exists_pow_mul_mvEval_eq_eval_of_laurent : ∀ (σ : Type) (g : σ → ℂ → ℂ), (∀ a, ∃ (N : ℕ) (p : Polynomial ℂ), ∀ t : ℂ, t ≠ 0 → t ^ N * g a t = p.eval t) → ∀ Q : MvPolynomial σ ℂ, ∃ (N : ℕ) (p : Polynomial ℂ), ∀ t : ℂ, t ≠ 0 → t ^ N * MvPolynomial.eval (fun a => g a t) Q = p.eval t := by sorry
