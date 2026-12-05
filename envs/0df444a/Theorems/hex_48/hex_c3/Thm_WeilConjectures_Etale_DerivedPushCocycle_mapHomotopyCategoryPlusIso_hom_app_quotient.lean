-- Prove2me | Theorems.hex_48.hex_c3.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusIso_hom_app_quotient
-- name    : WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlusIso_hom_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:16.88428+00:00
-- url     : https://prove2.me/theorems/48c3805e-9582-5e78-889b-ace1d505b6d2
-- title:
--   An isomorphism of functors acts termwise on $K^+$
-- statement:
--   For an isomorphism $a:F\cong G$ of additive functors, the induced isomorphism on $K^+$ at the image of a complex $L$ is the image of the termwise isomorphism.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Termwise computation on bounded below complexes. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

theorem WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlusIso_hom_app_quotient {F G : A ⥤ B} [F.Additive] [G.Additive]
    (a : F ≅ G) (L : CochainComplex.Plus A) :
    ((Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F)).symm ≪≫
        Functor.mapHomotopyCategoryPlusCompIso (Functor.leftUnitor F ≪≫ a)).hom.app
          ((HomotopyCategory.Plus.quotient A).obj L) =
      (HomotopyCategory.Plus.quotient B).map
        (X := F.mapCochainComplexPlus.obj L) (Y := G.mapCochainComplexPlus.obj L)
        (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex a.hom (ComplexShape.up ℤ)).app L.obj)) := by sorry
