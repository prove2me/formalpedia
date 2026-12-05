-- Prove2me | Theorems.hex_a6.hex_6f.Thm_WeilConjectures_Homological_rightDerivedFunctorPlusUnit_comp_derivedPushResolutionIso_hom
-- name    : WeilConjectures.Homological.rightDerivedFunctorPlusUnit_comp_derivedPushResolutionIso_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:42.890226+00:00
-- url     : https://prove2.me/theorems/a66f3388-a9ab-5b1d-9488-fe25c848a21c
-- title:
--   The derived unit followed by the resolution isomorphism is the identity
-- statement:
--   For an additive $F$ and an injective resolution $S$ of $Y$, the derived unit at $S$, followed by $RF$ of the inverse augmentation and the identification $RF(Y[0])\cong F(S)$, is the identity.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e6.hex_50.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushResolutionNat

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus toResolutionPlus derivedPushResolutionIso)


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
omit [HasDerivedCategory C]

theorem WeilConjectures.Homological.rightDerivedFunctorPlusUnit_comp_derivedPushResolutionIso_hom {E : Type*} [Category* E]
    [Abelian E] [HasDerivedCategory E] (F : A ⥤ E) [F.Additive] {Y : A}
    (S : InjectiveResolution Y) :
    F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus S)) ≫
        F.rightDerivedFunctorPlus.map (inv (toResolutionPlus S)) ≫
          (derivedPushResolutionIso F S).hom = 𝟙 _ := by sorry
