-- Prove2me | Theorems.hex_c8.hex_07.Thm_GlobalTheory_laurent_poly_eval_of_laurent
-- name    : GlobalTheory.laurent_poly_eval_of_laurent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:02:52.567411+00:00
-- url     : https://prove2.me/theorems/c8073f09-5a13-4ed9-905a-c0bbde64f069
-- title:
--   Global Theory: laurent poly eval of laurent
-- statement:
--   The Global Theory construction uses the laurent poly eval of laurent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LaurentPolyEvalOfLaurent.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LaurentPolyEvalOfLaurent.lean#L7-L28

import Mathlib
import Definitions.hex_45.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentPolyEvalOfLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.laurent_poly_eval_of_laurent :
    ∀ (σ : Type) (g : σ → ℂ → ℂ), (∀ a, ∃ (N : ℕ) (p : Polynomial ℂ), ∀ t : ℂ, t ≠ 0 → t ^ N * g a t = p.eval t) →
      ∀ Q : MvPolynomial σ ℂ, ∃ (N : ℕ) (p : Polynomial ℂ), ∀ t : ℂ, t ≠ 0 →
        t ^ N * MvPolynomial.eval (fun a => g a t) Q = p.eval t := by sorry
