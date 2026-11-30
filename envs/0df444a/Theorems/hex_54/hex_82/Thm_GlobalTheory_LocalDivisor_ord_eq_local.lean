-- Prove2me | Theorems.hex_54.hex_82.Thm_GlobalTheory_LocalDivisor_ord_eq_local
-- name    : GlobalTheory.LocalDivisor.ord_eq_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:05:51.130794+00:00
-- url     : https://prove2.me/theorems/5482e669-af6d-5722-a5ec-975db1a026ad
-- title:
--   Local Divisor: ord eq local
-- statement:
--   The Local Divisor construction uses the ord eq local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L183-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L183-L200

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

theorem GlobalTheory.LocalDivisor.ord_eq_local (τ : E ≃+* E) (hτ : ∀ x, τ (τ x) = x) (P : HeightOneSpectrum (𝓞 E))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hP : (ℓ : 𝓞 E) ∈ P.asIdeal) {l : E} (hl : l ≠ 0) {c : ℚ} {a : E}
    (hc : c ≠ 0) (ha : a ≠ 0) {d : ℕ} (hd : ¬ ℓ ∣ d)
    (h1 : IsIntegral ℤ ((d : E) * (l * ((c : E) * a * τ a)⁻¹)))
    (h2 : IsIntegral ℤ ((d : E) * ((c : E) * a * τ a) * l⁻¹)) :
    ord P l = ord P (c : E) + ord P a + ord (primeMap τ P) a := by sorry
