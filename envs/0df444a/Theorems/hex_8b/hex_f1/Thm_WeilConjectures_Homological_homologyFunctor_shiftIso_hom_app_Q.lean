-- Prove2me | Theorems.hex_8b.hex_f1.Thm_WeilConjectures_Homological_homologyFunctor_shiftIso_hom_app_Q
-- name    : WeilConjectures.Homological.homologyFunctor_shiftIso_hom_app_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:25.970157+00:00
-- url     : https://prove2.me/theorems/8bf12711-31ed-5861-af1f-514242ca70cf
-- title:
--   The shift identification of cohomology on the image of a complex
-- statement:
--   For $n+a=a'$ and a complex $K$, $H^a$ of the commutation of the localization with shifts, followed by the identification $H^a(K[n])\cong H^{a'}(K)$ in $D$, is the corresponding identification on complexes.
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

theorem WeilConjectures.Homological.homologyFunctor_shiftIso_hom_app_Q (n a a' : ℤ) (h : n + a = a') (K : CochainComplex A ℤ) :
    (DerivedCategory.homologyFunctor A a).map ((DerivedCategory.Q.commShiftIso n).hom.app K) ≫
        ((DerivedCategory.homologyFunctor A 0).shiftIso n a a' h).hom.app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctorFactors A a).hom.app (K⟦n⟧) ≫
        ((HomologicalComplex.homologyFunctor A (.up ℤ) 0).shiftIso n a a' h).hom.app K ≫
        (DerivedCategory.homologyFunctorFactors A a').inv.app K := by sorry
