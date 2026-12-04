-- Prove2me | Theorems.hex_93.hex_f8.Thm_GroundTheory_Global_RationalSymbol_apply_of_pow_eq_one_of_prime_pow
-- name    : GroundTheory.Global.RationalSymbol.apply_of_pow_eq_one_of_prime_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:52:02.006506+00:00
-- url     : https://prove2.me/theorems/93f8c7c3-7482-5a23-a89f-5d45bf40b762
-- title:
--   Rational Symbol: apply of pow eq one of prime pow
-- statement:
--   The Rational Symbol construction uses the apply of pow eq one of prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L75-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean#L75-L91

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Theorems.hex_66.hex_88.Thm_GroundTheory_LocalField_Padic_apply_of_pow_eq_one_of_prime_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))

theorem GroundTheory.Global.RationalSymbol.apply_of_pow_eq_one_of_prime_pow (x : (v.adicCompletion ℚ)ˣ) (u : ℤ_[prime v]ˣ) (r : ℤ)
    (hx : padicRingEquiv v x = ((u : ℤ_[prime v]) : ℚ_[prime v]) * (prime v : ℚ_[prime v]) ^ r)
    {τ : AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ)}
    (hτ : (τ : TopologicalAbelianization (AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ))) =
        LocalField.localReciprocityLimit (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) x)
    {n : ℕ} {y : AlgebraicClosure (v.adicCompletion ℚ)} (hy : y ^ (prime v ^ n) = 1) :
    τ y = y ^ (PadicInt.toZModPow n ((u⁻¹ : ℤ_[prime v]ˣ) : ℤ_[prime v])).val := by sorry
