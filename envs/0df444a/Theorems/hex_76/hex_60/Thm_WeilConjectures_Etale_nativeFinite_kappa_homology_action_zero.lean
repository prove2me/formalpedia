-- Prove2me | Theorems.hex_76.hex_60.Thm_WeilConjectures_Etale_nativeFinite_kappa_homology_action_zero
-- name    : WeilConjectures.Etale.nativeFinite_kappa_homology_action_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:11.030104+00:00
-- url     : https://prove2.me/theorems/76602aae-554a-5ed1-a1d2-30ff43ab8762
-- title:
--   Action of $\kappa$ in degree zero through the chosen resolutions
-- statement:
--   For finite $p$ and $F$ with injective resolution $R$ and $J=p_*R$, $\kappa$ followed by the degree-zero reading for $q$ and $J$ equals the degree-zero reading for $qp$ and $R$ followed by $\Gamma_0$.
--   For finite $p:P\to Q$ and $q:Q\to S$, $\kappa$ is the composite $R(qp)_*F\cong Rq_*Rp_*F\cong Rq_*p_*F$ read in cohomology through chosen injective resolutions.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4, p. 215; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_8a.hex_3d.Def_WeilConjectures_Etale_NativeFiniteKappaHomologyActionDegDefs
import Definitions.hex_36.hex_38.Def_WeilConjectures_Etale_O4e8e0

attribute [local instance] WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteKappaHomologyAction

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
open WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.nativeFinite_kappa_homology_action_zero
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((0 : ℕ) : ℤ)
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H 0).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G 0).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom ((0 : ℕ) : ℤ) ≫ tG.hom
    let a := rightDerivedPlusReadNatIso H 0 ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) 0).symm
    let b := rightDerivedPlusReadNatIso G 0 ≪≫
      (higherDirectImageRightDerivedNatIso q 0).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    κ ≫ (o4e8e0 q J).hom =
      (o4e8e0 (p ≫ q) R).hom ≫ Γ := by sorry
