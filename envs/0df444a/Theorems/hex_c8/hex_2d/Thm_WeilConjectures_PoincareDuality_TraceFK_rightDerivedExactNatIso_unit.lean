-- Prove2me | Theorems.hex_c8.hex_2d.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedExactNatIso_unit
-- name    : WeilConjectures.PoincareDuality.TraceFK.rightDerivedExactNatIso_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:30.766606+00:00
-- url     : https://prove2.me/theorems/c82d73a7-54b7-5e7d-bdfa-73ab3a326e82
-- title:
--   The unit of the derived functor of an exact functor
-- statement:
--   Here `pullPlus F` is the functor induced on bounded-below derived categories by an exact functor $F$. The unit of $RF$ followed by $RF\cong$ `pullPlus F` is the canonical factorization.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.TraceFormula
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    [EnoughInjectives A]

theorem WeilConjectures.PoincareDuality.TraceFK.rightDerivedExactNatIso_unit (F : A ⥤ B)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : HomotopyCategory.Plus A) :
    F.rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedExactNatIso F).hom.app (DerivedCategory.Plus.Qh.obj K) =
      (pullFactors F).inv.app K := by sorry
