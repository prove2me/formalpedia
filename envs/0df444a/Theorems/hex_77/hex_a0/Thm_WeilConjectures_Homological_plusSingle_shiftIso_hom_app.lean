-- Prove2me | Theorems.hex_77.hex_a0.Thm_WeilConjectures_Homological_plusSingle_shiftIso_hom_app
-- name    : WeilConjectures.Homological.plusSingle_shiftIso_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:33.245742+00:00
-- url     : https://prove2.me/theorems/77a0e715-524d-52cb-bc27-8412c856f79b
-- title:
--   The shift identifications of single complexes in $D^+$ and in $D$
-- statement:
--   For $n+a=a'$ and $X$, the identification $X[-a]\cong(X[-a'])[n]$ in $D^+$, viewed in $D$, is the commutation of the inclusion with shifts followed by the identification in $D$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
omit [HasDerivedCategory B]

theorem WeilConjectures.Homological.plusSingle_shiftIso_hom_app (n a a' : ℤ) (h : n + a = a') (X : A) :
    DerivedCategory.Plus.ι.map (((DerivedCategory.Plus.singleFunctors A).shiftIso n a a' h).hom.app X) =
      (DerivedCategory.Plus.ι.commShiftIso n).hom.app ((DerivedCategory.Plus.singleFunctor A a').obj X) ≫
        ((DerivedCategory.singleFunctors A).shiftIso n a a' h).hom.app X := by sorry
