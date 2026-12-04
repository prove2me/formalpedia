-- Prove2me | Theorems.hex_aa.hex_a0.Thm_GroundTheory_Global_RationalSymbol_localSymbol_prime_at_other
-- name    : GroundTheory.Global.RationalSymbol.localSymbol_prime_at_other
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:38:46.065351+00:00
-- url     : https://prove2.me/theorems/aaa07794-0469-5e3b-b8eb-43a85595cecc
-- title:
--   Rational Symbol: local Symbol prime at other
-- statement:
--   The Rational Symbol construction uses the local Symbol prime at other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L150-L155

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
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
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
variable {L}

theorem GroundTheory.Global.RationalSymbol.localSymbol_prime_at_other {v₀ v' : HeightOneSpectrum (𝓞 ℚ)} (h : v₀ ≠ v') {n : ℕ} {ζ : L}
    (hζ : ζ ^ (prime v₀ ^ n) = 1) :
    localSymbol L v₀ (finiteProj v₀ (diagonal ℚ (primeRat v'))) ζ =
      ζ ^ (PadicInt.toZModPow n (((primeUnit h)⁻¹ : ℤ_[prime v₀]ˣ) : ℤ_[prime v₀])).val := by sorry
