-- Prove2me | Theorems.hex_ac.hex_12.Thm_GroundTheory_Global_RationalSymbol_coe_primeUnit
-- name    : GroundTheory.Global.RationalSymbol.coe_primeUnit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:38.982054+00:00
-- url     : https://prove2.me/theorems/ac120aa2-b31d-5154-a8cf-a96e300b3f27
-- title:
--   Rational Symbol: coe prime Unit
-- statement:
--   The Rational Symbol construction uses the coe prime Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L101-L103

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

theorem GroundTheory.Global.RationalSymbol.coe_primeUnit {v v' : HeightOneSpectrum (𝓞 ℚ)} (h : v ≠ v') :
    ((primeUnit h : ℤ_[prime v]ˣ) : ℤ_[prime v]) = (prime v' : ℤ_[prime v]) := by sorry
