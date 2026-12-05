-- Prove2me | Theorems.hex_cf.hex_0e.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlusAdjunction_counit_app_quotient
-- name    : WeilConjectures.Homological.mapHomotopyCategoryPlusAdjunction_counit_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:24.490805+00:00
-- url     : https://prove2.me/theorems/cf0eb117-cc1d-5312-9875-65e3ee330251
-- title:
--   The counit of an adjunction of exact functors on bounded below homotopy categories
-- statement:
--   For an adjunction $F\dashv G$ of additive functors, the counit of the induced adjunction on $K^+$ at the image of a bounded below complex $M$ is the image of the termwise counit $FG(M)\to M$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5), p. 90; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_a1.Def_WeilConjectures_Homological_MapHomologicalComplexUnit

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

theorem WeilConjectures.Homological.mapHomotopyCategoryPlusAdjunction_counit_app_quotient (adj : F ⊣ G)
    (M : CochainComplex.Plus D) :
    (mapHomotopyCategoryPlusAdjunction adj).counit.app ((HomotopyCategory.Plus.quotient D).obj M) =
      (HomotopyCategory.Plus.quotient D).map
        (X := F.mapCochainComplexPlus.obj (G.mapCochainComplexPlus.obj M)) (Y := M)
        (ObjectProperty.homMk ((mapHomologicalComplexCounit adj (ComplexShape.up ℤ)).app M.obj)) := by sorry
