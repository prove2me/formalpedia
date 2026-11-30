-- Prove2me | Theorems.hex_54.hex_62.Thm_GlobalTheory_T_strip_eval_polynomial_decay_mul_im_rpow
-- name    : GlobalTheory.T.strip_eval_polynomial_decay_mul_im_rpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:18:00.283878+00:00
-- url     : https://prove2.me/theorems/546262f5-9b79-59d3-8922-5a5af21a7fed
-- title:
--   T: strip eval polynomial decay mul im rpow
-- statement:
--   The T construction uses the strip eval polynomial decay mul im rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StripEvalPolynomialDecayMulImRpowStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StripEvalPolynomialDecayMulImRpowStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripEvalPolynomialDecayMulImRpow
import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_6d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripEvalPolynomialDecayMulImRpowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.strip_eval_polynomial_decay_mul_im_rpow : ∀ (w n : ℕ) (a : ℂ) (V : ℍ → ℂ[X]) (C' c : ℝ), 1 ≤ w → 0 < c → (∀ τ, V τ ∈ degreeLT ℂ (w + 1)) → (∀ τ : ℍ, 1 ≤ τ.im → ∀ j ≤ w, ‖(V τ - C a).coeff j‖ ≤ C' * Real.exp (-c * τ.im) * (1 + ‖(τ : ℂ)‖) ^ w) → ∀ ε > 0, ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → 0 ≤ τ.re → τ.re ≤ n → ‖(V τ).eval (τ : ℂ)‖ * τ.im ^ (-(w : ℝ) / 2) < ε := by sorry
