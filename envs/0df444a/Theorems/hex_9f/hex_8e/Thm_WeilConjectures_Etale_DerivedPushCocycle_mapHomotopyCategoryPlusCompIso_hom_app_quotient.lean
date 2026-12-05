-- Prove2me | Theorems.hex_9f.hex_8e.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_hom_app_quotient
-- name    : WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlusCompIso_hom_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:14.444443+00:00
-- url     : https://prove2.me/theorems/9f8ed823-cd24-52a7-a6ce-9608aa13144e
-- title:
--   The composition isomorphism of functors on $K^+$ is computed termwise
-- statement:
--   For additive $F$, $G$, $H$ and $e:FG\cong H$, the induced isomorphism on $K^+$ at the image of a complex $L$ is the image of the termwise isomorphism $e$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Termwise computation on bounded below complexes. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

theorem WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlusCompIso_hom_app_quotient
    {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [G.Additive] [H.Additive]
    (e : F ⋙ G ≅ H) (L : CochainComplex.Plus A) :
    (Functor.mapHomotopyCategoryPlusCompIso e).hom.app ((HomotopyCategory.Plus.quotient A).obj L) =
      (HomotopyCategory.Plus.quotient C).map
        (X := G.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj L))
        (Y := H.mapCochainComplexPlus.obj L) (ObjectProperty.homMk
          ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).hom.app L.obj)) := by sorry
