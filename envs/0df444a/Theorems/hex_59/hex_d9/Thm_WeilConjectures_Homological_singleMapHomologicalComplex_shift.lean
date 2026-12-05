-- Prove2me | Theorems.hex_59.hex_d9.Thm_WeilConjectures_Homological_singleMapHomologicalComplex_shift
-- name    : WeilConjectures.Homological.singleMapHomologicalComplex_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:38.088044+00:00
-- url     : https://prove2.me/theorems/59d9a443-bd6c-5c8d-b2a9-5d80baaa9882
-- title:
--   $F(X[-a])\cong(FX)[-a]$ on complexes commutes with shifts
-- statement:
--   For an additive $F$, $n+a=a'$ and $X$, the identifications on complexes for $a$ and $a'$ are compatible with the shift identifications of single complexes and the commutation of $F$ with shifts.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
omit [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem WeilConjectures.Homological.singleMapHomologicalComplex_shift (n a a' : ℤ) (h : n + a = a') (X : A) :
    (F.mapHomologicalComplex (.up ℤ)).map
        (((CochainComplex.singleFunctors A).shiftIso n a a' h).hom.app X) ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) a).hom.app X =
    ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app
        ((HomologicalComplex.single A (.up ℤ) a').obj X) ≫
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) a').hom.app X)⟦n⟧' ≫
      ((CochainComplex.singleFunctors B).shiftIso n a a' h).hom.app (F.obj X) := by sorry
