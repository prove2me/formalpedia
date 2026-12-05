-- Prove2me | Theorems.hex_76.hex_dc.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_shift
-- name    : WeilConjectures.Homological.mapDerivedCategorySingleFunctor_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:30.391549+00:00
-- url     : https://prove2.me/theorems/76dcd546-d579-59e2-a02b-1f20ef9b06f7
-- title:
--   $D(F)(X[-a])\cong(FX)[-a]$ commutes with shifts
-- statement:
--   For an exact $F$, $n+a=a'$ and $X$, the identifications $D(F)(X[-a])\cong(FX)[-a]$ for $a$ and $a'$ are compatible with the shift identifications of single complexes.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms); Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

theorem WeilConjectures.Homological.mapDerivedCategorySingleFunctor_shift (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (n a a' : ℤ) (h : n + a = a') (X : A) :
    F.mapDerivedCategory.map (((DerivedCategory.singleFunctors A).shiftIso n a a' h).hom.app X) ≫
        (F.mapDerivedCategorySingleFunctor a).hom.app X =
      (F.mapDerivedCategory.commShiftIso n).hom.app ((DerivedCategory.singleFunctor A a').obj X) ≫
        ((F.mapDerivedCategorySingleFunctor a').hom.app X)⟦n⟧' ≫
        ((DerivedCategory.singleFunctors B).shiftIso n a a' h).hom.app (F.obj X) := by sorry
