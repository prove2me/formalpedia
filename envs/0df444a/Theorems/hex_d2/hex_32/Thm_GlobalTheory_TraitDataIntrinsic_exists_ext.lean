-- Prove2me | Theorems.hex_d2.hex_32.Thm_GlobalTheory_TraitDataIntrinsic_exists_ext
-- name    : GlobalTheory.TraitDataIntrinsic.exists_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:06:18.400961+00:00
-- url     : https://prove2.me/theorems/d232a203-f9e3-5190-a122-feec78f1da6e
-- title:
--   Trait Data Intrinsic: exists ext
-- statement:
--   The Trait Data Intrinsic construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/DataAtTraitsOfTraitData.lean#L86-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/DataAtTraitsOfTraitData.lean#L86-L101

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_73.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_LocalFramePowerSections
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_96.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DataAtTraitsOfTraitData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TraitDataIntrinsic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)

theorem GlobalTheory.TraitDataIntrinsic.exists_ext {R₁ : Type} [CommRing R₁] [IsDomain R₁] {r : O →+* R₁} {y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c}
    (h : y₁ ≫ pullback.snd _ _ ≫ spMap β = Out.jK R₁ ≫ spMap r) {W : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] (ρ : R₁ →+* W) (κ : FractionRing R₁ →+* FractionRing W)
    (hκ : ∀ x, κ (algebraMap R₁ _ x) = algebraMap W _ (ρ x)) :
    ∃ χ : Sp W ⟶ Y.X, spMap κ ≫ y₁ ≫ Y.j = Out.jK W ≫ χ := by sorry
