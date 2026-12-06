-- Prove2me | Theorems.hex_ad.hex_59.Thm_WeilConjectures_CurveTrace_mappedExtResolution_presentation
-- name    : WeilConjectures.CurveTrace.mappedExtResolution_presentation
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T14:54:27.283948+00:00
-- url     : https://prove2.me/theorems/ad596d7f-dc1d-5bc0-9e23-037c724b2dcf
-- title:
--   Presentation of the image of an Ext class under an exact functor through mapped injective resolutions
-- statement:
--   Let $F:\mathcal C\to\mathcal D$ be an exact functor between abelian categories with derived categories, preserving injective objects. Let $R$ be an injective resolution of $Y$ and $x$ an $n$-cocycle of $\operatorname{Hom}^\bullet(X[0],R)$, with Ext class $[x]\in\operatorname{Ext}^n(X,Y)$. Then the image $F([x])\in\operatorname{Ext}^n(FX,FY)$, composed with the identification of $FY$ with the injective resolution $F(R)$, equals the class of the image cocycle $F(x)$ (as morphisms in $D(\mathcal D)$).
-- source:
--   The Stacks Project, Derived Categories, Lemma 13.27.2 (Tag 06XR) and Section 13.18 (Tag 013G). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_75.hex_31.Def_WeilConjectures_CurveTrace_ExactFunctorCocycleFactorsDerived
import Definitions.hex_e2.hex_b8.Def_WeilConjectures_CurveTrace_ExtResolutionPresentation
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Definitions.hex_97.hex_a9.Def_WeilConjectures_CurveTrace_ShiftedConjugationSquare
import Definitions.hex_56.hex_f6.Def_WeilConjectures_CurveTrace_ShiftedMapComposition

set_option autoImplicit false
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex
universe w w' u u' v v' t t'

theorem WeilConjectures.CurveTrace.mappedExtResolution_presentation {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D] [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D] [HasExt.{w} C] [HasExt.{w'} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.PreservesInjectiveObjects] {X Y : C} (R : InjectiveResolution Y) {n : ℕ} (x : Cocycle ((singleFunctor C 0).obj X) R.cochainComplex n) :
    ((R.extEquivCohomologyClass.symm (.mk x)).mapExactFunctor F).hom ≫
        ((DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj Y) ≫
          DerivedCategory.Q.map (exactMappedInjectiveResolution F R).ι' ≫
          DerivedCategory.Q.map (exactMappedInjectiveResolutionCochainIso F R).hom)⟦(n : ℤ)⟧' =
      (DerivedCategory.singleFunctorIsoCompQ D 0).hom.app (F.obj X) ≫
        DerivedCategory.Q.map ((F.mapCochainComplexSingleFunctor 0).inv.app X) ≫
        ShiftedHom.map
          (ShiftedHom.map (Cocycle.equivHomShift.symm x) (F.mapHomologicalComplex (ComplexShape.up ℤ)))
          DerivedCategory.Q := by sorry
