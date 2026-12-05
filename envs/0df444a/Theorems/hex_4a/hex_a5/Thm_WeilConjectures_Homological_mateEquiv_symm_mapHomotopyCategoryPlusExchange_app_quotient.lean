-- Prove2me | Theorems.hex_4a.hex_a5.Thm_WeilConjectures_Homological_mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient
-- name    : WeilConjectures.Homological.mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:50.847406+00:00
-- url     : https://prove2.me/theorems/4aa5159e-75fa-59c0-a75b-64f6642a7ced
-- title:
--   The mate of an exchange on bounded below homotopy categories is computed termwise
-- statement:
--   For adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ and an exchange isomorphism $\varepsilon:R_1G\cong HR_2$, the mate of the induced exchange on $K^+$ at the image of a complex $L$ is the image of the termwise mate of $\varepsilon$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]

theorem WeilConjectures.Homological.mateEquiv_symm_mapHomotopyCategoryPlusExchange_app_quotient
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ G ≅ H ⋙ R₂) (L : CochainComplex.Plus A) :
    ((mateEquiv (mapHomotopyCategoryPlusAdjunction adj₁)
          (mapHomotopyCategoryPlusAdjunction adj₂)).symm
        (mapHomotopyCategoryPlusExchange ε)).app ((HomotopyCategory.Plus.quotient A).obj L) =
      (HomotopyCategory.Plus.quotient D).map
        (X := L₂.mapCochainComplexPlus.obj (G.mapCochainComplexPlus.obj L))
        (Y := H.mapCochainComplexPlus.obj (L₁.mapCochainComplexPlus.obj L))
        (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex
          ((mateEquiv adj₁ adj₂).symm ε.hom) (ComplexShape.up ℤ)).app L.obj)) := by sorry
