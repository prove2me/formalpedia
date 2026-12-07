-- Prove2me | Theorems.hex_a3.hex_97.Thm_WeilConjectures_Homological_derivedHomologyNatIso_shift_Q
-- name    : WeilConjectures.Homological.derivedHomologyNatIso_shift_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:49.259986+00:00
-- url     : https://prove2.me/theorems/a3971455-0b57-5f25-ad90-2464a32d6429
-- title:
--   $H^aD(F)\cong FH^a$ commutes with shifts, on the image of a complex
-- statement:
--   Form of `derivedHomologyNatIso_shift` at the image of a complex $K$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
local notation "dHN" => WeilConjectures.PoincareDuality.TraceFK.derivedHomologyNatIso

theorem WeilConjectures.Homological.derivedHomologyNatIso_shift_Q (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (n a a' : ℤ) (h : n + a = a') (K : CochainComplex A ℤ) :
    (DerivedCategory.homologyFunctor B a).map
        ((F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj K)) ≫
      ((DerivedCategory.homologyFunctor B 0).shiftIso n a a' h).hom.app
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
      (dHN F a').hom.app (DerivedCategory.Q.obj K) =
    (dHN F a).hom.app ((DerivedCategory.Q.obj K)⟦n⟧) ≫
      F.map (((DerivedCategory.homologyFunctor A 0).shiftIso n a a' h).hom.app
        (DerivedCategory.Q.obj K)) := by sorry
