-- Prove2me | Theorems.hex_4c.hex_06.Thm_GlobalTheory_IntegralDescent_exists_not_dvd_isIntegral_mul
-- name    : GlobalTheory.IntegralDescent.exists_not_dvd_isIntegral_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:58:48.822789+00:00
-- url     : https://prove2.me/theorems/4c06c51e-a371-5bbe-af6a-2ecea9a6fd9d
-- title:
--   Integral Descent: exists not dvd is Integral mul
-- statement:
--   The Integral Descent construction uses the exists not dvd is Integral mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoprimeMulIsIntegralOfPadicIntegral.lean#L29-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoprimeMulIsIntegralOfPadicIntegral.lean#L29-L63

import Mathlib
import Definitions.hex_f0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMinpolyMemAdicCompletionIntegers
import Definitions.hex_9a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeMulIsIntegralOfPadicIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open Polynomial
open GlobalTheory GlobalTheory.IntegralDescent

theorem GlobalTheory.IntegralDescent.exists_not_dvd_isIntegral_mul : ∀ (E : Type) [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E] (ℓ : ℕ) [Fact ℓ.Prime] (w : E), IsIntegral ℤ_[ℓ] ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] w) → ∃ d : ℕ, ¬ ℓ ∣ d ∧ IsIntegral ℤ ((d : E) * w) := by sorry
