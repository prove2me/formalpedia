-- Prove2me | Theorems.hex_c4.hex_7f.Thm_GlobalTheory_Obs_Model_isOb1_zero
-- name    : GlobalTheory.Obs.Model.isOb1_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:55:16.048598+00:00
-- url     : https://prove2.me/theorems/c47fc3c5-c70f-509d-96d4-959a57d6f0ae
-- title:
--   Model: is Ob1 zero
-- statement:
--   The Model construction uses the is Ob1 zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean#L101-L106

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.Model
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀}
variable (hI : I ^ 2 = 0) (hs : Function.Surjective π) (hk : RingHom.ker π = I)
variable {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {C C' : Type} [Category.{0} C] [Category.{0} C'] {F : C ⥤ CommAlgCat.{0} R₀} {F' : C' ⥤ CommAlgCat.{0} R₀}
include hI hs

theorem GlobalTheory.Obs.Model.isOb1_zero (L : Pre I π F) (L' : Pre I π F') (n : CoefMap (RingHom.id R₀) F F')
    (l : ∀ T : C', L.B (n.G.obj T) →ₐ[R] L'.B T) (h : L.IsNat L' n l) (α : Aug I π R₁) (w : Glob1 F) :
    L.IsOb1 L' n l α w 0 := by sorry
