-- Prove2me | Theorems.hex_86.hex_f1.Thm_GroundTheory_Global_RationalSymbol_exists_finprod_eq_prod_mul
-- name    : GroundTheory.Global.RationalSymbol.exists_finprod_eq_prod_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:38:25.543822+00:00
-- url     : https://prove2.me/theorems/86f11fee-716f-5757-b2fd-e5bbd6c8e1db
-- title:
--   Rational Symbol: exists finprod eq prod mul
-- statement:
--   The Rational Symbol construction uses the exists finprod eq prod mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L54-L60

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

theorem GroundTheory.Global.RationalSymbol.exists_finprod_eq_prod_mul {ι G : Type*} [CommGroup G] (H : Subgroup G) {f : ι → G}
    (hf : (Function.mulSupport f).Finite) (T : Finset ι) (hT : ∀ i ∉ T, f i ∈ H) :
    ∃ h ∈ H, ∏ᶠ i, f i = (∏ i ∈ T, f i) * h := by sorry
