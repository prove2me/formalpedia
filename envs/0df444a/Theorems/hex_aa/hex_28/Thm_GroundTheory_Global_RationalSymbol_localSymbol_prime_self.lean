-- Prove2me | Theorems.hex_aa.hex_28.Thm_GroundTheory_Global_RationalSymbol_localSymbol_prime_self
-- name    : GroundTheory.Global.RationalSymbol.localSymbol_prime_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:38:47.846048+00:00
-- url     : https://prove2.me/theorems/aa28bfe5-cea6-5208-9404-684298df3b62
-- title:
--   Rational Symbol: local Symbol prime self
-- statement:
--   The Rational Symbol construction uses the local Symbol prime self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L142-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L142-L148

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

theorem GroundTheory.Global.RationalSymbol.localSymbol_prime_self (v₀ : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ} {ζ : L}
    (hζ : ζ ^ (prime v₀ ^ n) = 1) :
    localSymbol L v₀ (finiteProj v₀ (diagonal ℚ (primeRat v₀))) ζ = ζ := by sorry
