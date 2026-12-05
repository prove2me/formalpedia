-- Prove2me | Theorems.hex_69.hex_34.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_fac_app_single_resolution
-- name    : WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app_single_resolution
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:11.705162+00:00
-- url     : https://prove2.me/theorems/6934f1a6-3e6a-5dfa-b1e9-f23ad26b94ac
-- title:
--   The abstract derived base change map on a resolution, through the derived units
-- statement:
--   Form of `exactLeftDerivedBaseChange_app_single_resolution` read through the derived units of $P$ and $P'$ at the resolutions.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive functors $P$, $P'$ with right derived functors on $D^+$, and an exchange isomorphism $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange adj₁ adj₂ ε` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$ (the mate of the derived exchange).
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24 (base change map constructed on resolutions); Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange
import Definitions.hex_79.hex_28.Def_WeilConjectures_Homological_ResolutionPlusComparison
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus toResolutionPlus exactPlusSingleNatIso)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂)
  {X : A} (R : InjectiveResolution X) (R' : InjectiveResolution (L₁.obj X))
  (ψ : (L₁.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : L₁.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)
include hψ

theorem WeilConjectures.Homological.exactLeftDerivedBaseChange_fac_app_single_resolution :
    (pullPlus L₂).map (P.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus R))) ≫
        (pullPlus L₂).map (P.rightDerivedFunctorPlus.map (inv (toResolutionPlus R))) ≫
          (exactLeftDerivedBaseChange adj₁ adj₂ ε).app
              ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≫
            P'.rightDerivedFunctorPlus.map
              ((exactPlusSingleNatIso L₁ 0).hom.app X ≫ toResolutionPlus R') =
      (pullFactors L₂).hom.app (P.mapHomotopyCategoryPlus.obj
          ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus R))) ≫
        DerivedCategory.Plus.Qh.map
          ((HomotopyCategory.Plus.quotient D).map
            (X := L₂.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj (resolutionPlus R)))
            (Y := P'.mapCochainComplexPlus.obj (resolutionPlus R'))
            (ObjectProperty.homMk
                (X := L₂.mapCochainComplexPlus.obj
                  (P.mapCochainComplexPlus.obj (resolutionPlus R)))
                (Y := P'.mapCochainComplexPlus.obj
                  (L₁.mapCochainComplexPlus.obj (resolutionPlus R)))
                ((NatTrans.mapHomologicalComplex
                  ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app
                    (resolutionPlus R).obj) ≫
              P'.mapCochainComplexPlus.map (resolutionPlusComparison L₁ R R' ψ))) ≫
          P'.rightDerivedFunctorPlusUnit.app
            ((HomotopyCategory.Plus.quotient B).obj (resolutionPlus R')) := by sorry
