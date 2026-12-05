-- Prove2me | Theorems.hex_55.hex_5a.Thm_WeilConjectures_Homological_mapHomotopyCategory_commShiftIso_comp
-- name    : WeilConjectures.Homological.mapHomotopyCategory_commShiftIso_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:22.813205+00:00
-- url     : https://prove2.me/theorems/555a1360-fa78-57b9-8c65-3cc1ed13932f
-- title:
--   Commutation with shifts of a composite on homotopy categories
-- statement:
--   Same as `mapHomotopyCategoryPlus_commShiftIso_comp` on the full homotopy category of complexes indexed by $\mathbb Z$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]

theorem WeilConjectures.Homological.mapHomotopyCategory_commShiftIso_comp (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (a : ℤ) (X : HomotopyCategory A (.up ℤ)) :
    (L.mapHomotopyCategory _).map (((P.mapHomotopyCategory _).commShiftIso a).hom.app X) ≫
        ((L.mapHomotopyCategory _).commShiftIso a).hom.app ((P.mapHomotopyCategory _).obj X) =
      (((P ⋙ L).mapHomotopyCategory _).commShiftIso a).hom.app X := by sorry
