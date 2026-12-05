-- Prove2me | Theorems.hex_ce.hex_ee.Thm_WeilConjectures_Homological_rightDerivedExactNatIso_shiftCompat
-- name    : WeilConjectures.Homological.rightDerivedExactNatIso_shiftCompat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:33:19.165314+00:00
-- url     : https://prove2.me/theorems/ceee4ef1-0934-559a-b93e-fa0b41179731
-- title:
--   The isomorphism $RI\cong I^+$ for an exact $I$ is compatible with the shift step
-- statement:
--   For an exact functor $I$ between abelian categories (the source with enough injectives), the isomorphism $RI\cong I^+$ (`rightDerivedExactNatIso`) is compatible with `rfShift I` and the commutation of $I^+$ with shifts.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21, (2.1.1), pp. 38–39, and (2.2.7), pp. 45–46; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74, and Lemma 13.14.16 (tag 05T2), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (rfShift pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedExactNatIso)

theorem WeilConjectures.Homological.rightDerivedExactNatIso_shiftCompat {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (I : A ⥤ B) [I.Additive]
    [PreservesFiniteLimits I] [PreservesFiniteColimits I] :
    ShiftStep.Compat (rfShift I) (ShiftStep.ofCommShift (pullPlus I)) (rightDerivedExactNatIso I).hom := by sorry
