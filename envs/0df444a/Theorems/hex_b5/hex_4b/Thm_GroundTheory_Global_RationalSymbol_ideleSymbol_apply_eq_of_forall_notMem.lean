-- Prove2me | Theorems.hex_b5.hex_4b.Thm_GroundTheory_Global_RationalSymbol_ideleSymbol_apply_eq_of_forall_notMem
-- name    : GroundTheory.Global.RationalSymbol.ideleSymbol_apply_eq_of_forall_notMem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:38.932073+00:00
-- url     : https://prove2.me/theorems/b54b2037-4dcc-5ba9-adc1-68fa06471ca4
-- title:
--   Rational Symbol: idele Symbol apply eq of forall not Mem
-- statement:
--   The Rational Symbol construction uses the idele Symbol apply eq of forall not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L66-L77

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

theorem GroundTheory.Global.RationalSymbol.ideleSymbol_apply_eq_of_forall_notMem (y : IdeleGroup ℚ) (ζ : L)
    (T : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (hT : ∀ v ∉ T, localSymbol L v (finiteProj v y) ζ = ζ) :
    ideleSymbol ℚ L y ζ = (∏ v ∈ T, localSymbol L v (finiteProj v y))
      (infiniteLocalSymbol L default (infiniteProj default y) ζ) := by sorry
