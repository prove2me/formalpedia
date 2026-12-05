-- Prove2me | Theorems.hex_c3.hex_b2.Thm_WeilConjectures_Homological_plus_shiftIso_hom_app
-- name    : WeilConjectures.Homological.plus_shiftIso_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:33.874168+00:00
-- url     : https://prove2.me/theorems/c3b2ae8c-2dac-57a3-b81d-6f73035d11be
-- title:
--   The shift identification of cohomology in $D^+$ and in $D$
-- statement:
--   For $n+a=a'$ and $Y\in D^+$, the identification $H^a(Y[n])\cong H^{a'}(Y)$ in $D^+$ is $H^a$ of the commutation of the inclusion with shifts followed by the identification in $D$.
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

theorem WeilConjectures.Homological.plus_shiftIso_hom_app (n a a' : ℤ) (h : n + a = a') (Y : DerivedCategory.Plus A) :
    ((DerivedCategory.Plus.homologyFunctor A 0).shiftIso n a a' h).hom.app Y =
      (DerivedCategory.homologyFunctor A a).map ((DerivedCategory.Plus.ι.commShiftIso n).hom.app Y) ≫
        ((DerivedCategory.homologyFunctor A 0).shiftIso n a a' h).hom.app
          (DerivedCategory.Plus.ι.obj Y) := by sorry
