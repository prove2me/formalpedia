-- Prove2me | Theorems.hex_c6.hex_5f.Thm_GlobalTheory_PicAffineSpace_exists_ringEquiv_mvPolynomial
-- name    : GlobalTheory.PicAffineSpace.exists_ringEquiv_mvPolynomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:07:25.117993+00:00
-- url     : https://prove2.me/theorems/c65ff6fd-6060-586c-bddb-2988e3b5ad95
-- title:
--   Pic Affine Space: exists ring Equiv mv Polynomial
-- statement:
--   The Pic Affine Space construction uses the exists ring Equiv mv Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsLbIsoPullAffineSpace.lean#L195-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsLbIsoPullAffineSpace.lean#L195-L208

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqueFactorizationMonoidAddMonoidAlgebraOfFree
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_25.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLbIsoPullAffineSpace
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PicAffineSpace
variable {X Y : Scheme.{0}}

theorem GlobalTheory.PicAffineSpace.exists_ringEquiv_mvPolynomial {K σ : Type} [CommRing K] {f : X ⟶ Spec (CommRingCat.of K)}
    {p : Y ⟶ X} {f' : Y ⟶ Spec (CommRingCat.of (MvPolynomial σ K))}
    (H : IsPullback p f' f (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial σ K)))))
    {V : X.Opens} (hV : IsAffineOpen V) :
    ∃ E : MvPolynomial σ Γ(X, V) ≃+* Γ(Y, p ⁻¹ᵁ V), ∀ a, E (MvPolynomial.C a) = (p.app V).hom a := by sorry
