-- Prove2me | Theorems.hex_70.hex_31.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_kappa_homology_action
-- name    : WeilConjectures.PoincareDuality.TraceFK.nativeFinite_kappa_homology_action
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:28.676941+00:00
-- url     : https://prove2.me/theorems/7031aa25-4b26-5046-869e-4b8b0613f13e
-- title:
--   The derived comparison with a finite pushforward on homology
-- statement:
--   For $p:P\to Q$ finite and $q:Q\to S$, with an injective resolution $R$ of $F$ on $P$: the derived-category comparison is the homology map of the pushed-forward resolutions.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_d7.hex_52.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteKappaHomologyAction

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardNativeFiniteKappaHomologyAction

theorem WeilConjectures.PoincareDuality.TraceFK.nativeFinite_kappa_homology_action
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) 2
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H 2).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G 2).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom 2 ≫ tG.hom
    let a := rightDerivedPlusReadNatIso H 2 ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) 2).symm
    let b := rightDerivedPlusReadNatIso G 2 ≪≫
      (higherDirectImageRightDerivedNatIso q 2).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    κ ≫ (higherDirectImageIsoHomology q J 1).hom =
      (higherDirectImageIsoHomology (p ≫ q) R 1).hom ≫ Γ := by sorry
