-- Prove2me | Theorems.hex_7f.hex_d8.Thm_GlobalTheory_LocalDivisor_localDivisor
-- name    : GlobalTheory.LocalDivisor.localDivisor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:42.552214+00:00
-- url     : https://prove2.me/theorems/7fd85d46-634f-40cd-8cf0-ddb4d27d88e5
-- title:
--   Local Divisor: local Divisor
-- statement:
--   The Local Divisor construction uses the local Divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L202-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L202-L248

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LocalDivisor.localDivisor : ∀ (E : Type) [Field E] [NumberField E] (τ : E ≃+* E), (∀ x, τ (τ x) = x) →
    ∀ (S : Finset ℕ) (l : E), l ≠ 0 → τ l = l →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → ∃ (c : ℚ) (a : E), c ≠ 0 ∧ a ≠ 0 ∧ ∃ d : ℕ, ¬ ℓ ∣ d ∧
      IsIntegral ℤ ((d : E) * (l * ((c : E) * a * τ a)⁻¹)) ∧
      IsIntegral ℤ ((d : E) * ((c : E) * a * τ a) * l⁻¹)) →
    ∃ (c : ℚ) (f : HeightOneSpectrum (𝓞 E) → ℤ), c ≠ 0 ∧ (Function.support f).Finite ∧
      ∀ P : HeightOneSpectrum (𝓞 E), (∀ ℓ ∈ S, ℓ.Prime → ((ℓ : 𝓞 E) ∉ P.asIdeal)) →
        ord P l = ord P (c : E) + f P + f (primeMap τ P) := by sorry
