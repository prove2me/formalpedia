-- Prove2me | Theorems.hex_86.hex_ce.Thm_WeilConjectures_Homological_mapHomotopyCategoryAdjunction_counit_app_quotient
-- name    : WeilConjectures.Homological.mapHomotopyCategoryAdjunction_counit_app_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:24.225291+00:00
-- url     : https://prove2.me/theorems/86ce076e-5fd8-509d-b29c-1f6421b5c938
-- title:
--   The counit on homotopy categories, on the image of a complex
-- statement:
--   For an adjunction $F\dashv G$ of additive functors and a complex shape $c$ (homotopy categories as localizations), the counit of the induced adjunction on homotopy categories at the image of a complex $L$ is the composite of the canonical isomorphisms with the image of the counit on complexes at $L$.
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
variable (adj : F ⊣ G) (c : ComplexShape ι)
  [(HomotopyCategory.quotient C c).IsLocalization (HomologicalComplex.homotopyEquivalences C c)]
  [(HomotopyCategory.quotient D c).IsLocalization (HomologicalComplex.homotopyEquivalences D c)]

theorem WeilConjectures.Homological.mapHomotopyCategoryAdjunction_counit_app_quotient (L : HomologicalComplex D c) :
    (mapHomotopyCategoryAdjunction adj c).counit.app ((HomotopyCategory.quotient D c).obj L) =
      (F.mapHomotopyCategory c).map ((G.mapHomotopyCategoryFactors c).hom.app L) ≫
        (F.mapHomotopyCategoryFactors c).hom.app ((G.mapHomologicalComplex c).obj L) ≫
          (HomotopyCategory.quotient D c).map ((mapHomologicalComplexCounit adj c).app L) := by sorry
