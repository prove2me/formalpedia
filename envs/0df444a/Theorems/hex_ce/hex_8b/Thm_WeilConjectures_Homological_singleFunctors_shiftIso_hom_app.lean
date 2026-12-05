-- Prove2me | Theorems.hex_ce.hex_8b.Thm_WeilConjectures_Homological_singleFunctors_shiftIso_hom_app
-- name    : WeilConjectures.Homological.singleFunctors_shiftIso_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:35.716155+00:00
-- url     : https://prove2.me/theorems/ce8b9321-1271-584d-be6f-9bf13e820b43
-- title:
--   The shift identification of single complexes in $D$ through complexes
-- statement:
--   For $n+a=a'$ and $X$, the identification $X[-a]\cong(X[-a'])[n]$ in $D$ is the inverse commutation of the localization with shifts followed by the image of the identification on complexes.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
omit [Abelian B] [HasDerivedCategory B]

theorem WeilConjectures.Homological.singleFunctors_shiftIso_hom_app (n a a' : ℤ) (h : n + a = a') (X : A) :
    ((DerivedCategory.singleFunctors A).shiftIso n a a' h).hom.app X =
      (DerivedCategory.Q.commShiftIso n).inv.app ((HomologicalComplex.single A (.up ℤ) a').obj X) ≫
        DerivedCategory.Q.map (((CochainComplex.singleFunctors A).shiftIso n a a' h).hom.app X) := by sorry
