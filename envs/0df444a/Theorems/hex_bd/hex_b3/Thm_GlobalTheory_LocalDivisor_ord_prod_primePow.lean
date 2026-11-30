-- Prove2me | Theorems.hex_bd.hex_b3.Thm_GlobalTheory_LocalDivisor_ord_prod_primePow
-- name    : GlobalTheory.LocalDivisor.ord_prod_primePow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:05:58.521831+00:00
-- url     : https://prove2.me/theorems/bdb35906-936b-5727-bb1c-6e616189d2c3
-- title:
--   Local Divisor: ord prod prime Pow
-- statement:
--   The Local Divisor construction uses the ord prod prime Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L165-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L165-L176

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

theorem GlobalTheory.LocalDivisor.ord_prod_primePow (P : HeightOneSpectrum (𝓞 E)) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime)
    (k : ℕ → ℤ) {ℓ₀ : ℕ} (h0 : ℓ₀.Prime) (hm : (ℓ₀ : 𝓞 E) ∈ P.asIdeal) :
    ord P (((∏ ℓ ∈ T, (ℓ : ℚ) ^ k ℓ : ℚ) : E)) = if ℓ₀ ∈ T then k ℓ₀ * ord P (ℓ₀ : E) else 0 := by sorry
