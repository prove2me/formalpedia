-- Prove2me | Theorems.hex_b5.hex_2f.Thm_WeilConjectures_PoincareDuality_TraceFK_rho_eq_nativeComposition_exact
-- name    : WeilConjectures.PoincareDuality.TraceFK.rho_eq_nativeComposition_exact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:32.68274+00:00
-- url     : https://prove2.me/theorems/b52f92fe-8b6e-5bd7-a46e-b000e08b307a
-- title:
--   Two derived composition isomorphisms agree
-- statement:
--   For $P\circ G\cong H$ with $P$ exact, the comparison `rho` agrees with the native composition isomorphism.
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
variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
    [EnoughInjectives A] [EnoughInjectives B]
    (P : A ⥤ B) (G : B ⥤ D) (H : A ⥤ D)
    [P.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [P.PreservesInjectiveObjects]

theorem WeilConjectures.PoincareDuality.TraceFK.rho_eq_nativeComposition_exact
    (e : P ⋙ G ≅ H) (K : DerivedCategory.Plus A) :
    (rho P e.inv).app K =
      (rightDerivedOfNatIso e).inv.app K ≫
        (rightDerivedCompositionNatIso P G).hom.app K ≫
        G.rightDerivedFunctorPlus.map ((rightDerivedExactNatIso P).hom.app K) := by sorry
