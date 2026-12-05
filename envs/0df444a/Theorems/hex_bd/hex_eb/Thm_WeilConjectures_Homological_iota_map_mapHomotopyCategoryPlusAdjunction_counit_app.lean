-- Prove2me | Theorems.hex_bd.hex_eb.Thm_WeilConjectures_Homological_iota_map_mapHomotopyCategoryPlusAdjunction_counit_app
-- name    : WeilConjectures.Homological.iota_map_mapHomotopyCategoryPlusAdjunction_counit_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:24.581015+00:00
-- url     : https://prove2.me/theorems/bdeb8f09-5490-51ab-9d69-313d2a9eaac9
-- title:
--   The counit on bounded below homotopy categories is the counit on homotopy categories
-- statement:
--   For an adjunction $F\dashv G$ of additive functors between preadditive categories (with the homotopy categories as localizations), the counit of the induced adjunction on $K^+$ at $Y$, viewed in $K$, is the counit of the induced adjunction on $K$ at $Y$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_a1.Def_WeilConjectures_Homological_MapHomologicalComplexUnit

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] {ι : Type*}
variable (adj : F ⊣ G)
  [(HomotopyCategory.quotient C (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ))]
  [(HomotopyCategory.quotient D (ComplexShape.up ℤ)).IsLocalization
    (HomologicalComplex.homotopyEquivalences D (ComplexShape.up ℤ))]

theorem WeilConjectures.Homological.iota_map_mapHomotopyCategoryPlusAdjunction_counit_app (Y : HomotopyCategory.Plus D) :
    (HomotopyCategory.Plus.ι D).map ((mapHomotopyCategoryPlusAdjunction adj).counit.app Y) =
      (mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).counit.app
        ((HomotopyCategory.Plus.ι D).obj Y) := by sorry
