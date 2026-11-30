-- Prove2me | Theorems.hex_bb.hex_a1.Thm_GlobalTheory_linFunctional_translate_pow_firstOrder_eq_zero
-- name    : GlobalTheory.linFunctional_translate_pow_firstOrder_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:17.933807+00:00
-- url     : https://prove2.me/theorems/bba12731-476f-4e94-8ec1-b8bcf61faf76
-- title:
--   Global Theory: lin Functional translate pow first Order eq zero
-- statement:
--   The Global Theory construction uses the lin Functional translate pow first Order eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationDerivativeVanish.lean#L6-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationDerivativeVanish.lean#L6-L39

import Mathlib
import Definitions.hex_0a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationDerivativeVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory

theorem GlobalTheory.linFunctional_translate_pow_firstOrder_eq_zero (σ : Type) (Φ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (L P : MvPolynomial σ ℝ) (m : ℕ)
    (h : ∀ t : ℤ, Φ ((L + C (t : ℝ) * P) ^ (m + 1)) = Φ (L ^ (m + 1))) :
    Φ (P * L ^ m) = 0 := by sorry
