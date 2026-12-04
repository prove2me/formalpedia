-- Prove2me | Theorems.hex_6b.hex_64.Thm_P2M_GlobalTheory_CechPoset___bijective_of_affine_685da7f8a624
-- name    : P2M_GlobalTheory_CechPoset___bijective_of_affine_685da7f8a624
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:19.615891+00:00
-- url     : https://prove2.me/theorems/6b642c17-77e1-51ee-82fc-fcbb550d6de0
-- title:
--   P2 M Global Theory Cech Poset   bijective of affine 685da7f8a624: P2 M Global Theory Cech Poset   bijective of affine 685da7f8a624
-- statement:
--   The P2 M Global Theory Cech Poset   bijective of affine 685da7f8a624 construction uses the P2 M Global Theory Cech Poset   bijective of affine 685da7f8a624 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeTrivialBundleCechBijectiveOfAffine.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeTrivialBundleCechBijectiveOfAffine.lean#L18-L22

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Definitions.hex_42.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTrivialBundleCechBijectiveOfAffine
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechPoset
open GlobalTheory GlobalTheory.CechPoset

theorem P2M_GlobalTheory_CechPoset___bijective_of_affine_685da7f8a624 : ∀ {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {X X' : Scheme.{0}} {s : X ⟶ Sp R} {s' : X' ⟶ Sp R'} {φ : X' ⟶ X} (h : IsPullback φ s' s (spMap (algebraMap R R'))) {κ : Type} [LinearOrder κ] [Fintype κ] (D : κ → X.Opens) (hD' : ∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, φ ⁻¹ᵁ D i)), (∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i)) → ∀ p : ℕ, Function.Bijective (Φ h.w D hD' p) := by sorry

alias «GlobalTheory».«CechPoset».«Φ_bijective_of_affine» := P2M_GlobalTheory_CechPoset___bijective_of_affine_685da7f8a624
