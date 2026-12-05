-- Prove2me | Theorems.hex_9f.hex_5d.Thm_WeilConjectures_Homological_rightDerivedOfNatIso_rfShift
-- name    : WeilConjectures.Homological.rightDerivedOfNatIso_rfShift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:42.841014+00:00
-- url     : https://prove2.me/theorems/9f5dd32a-2194-535b-a5aa-cc1a530765c0
-- title:
--   The isomorphism of right derived functors induced by a natural isomorphism commutes with the shift step
-- statement:
--   For an isomorphism $a:F\cong F'$ of additive functors from an abelian category with enough injectives and $K\in D^+$, the induced isomorphism $RF\cong RF'$ at $K[1]$ followed by the step of $RF'$ equals the step of $RF$ followed by the induced isomorphism at $K$, shifted.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21, (2.1.1), pp. 38–39, and (2.2.7), pp. 45–46. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f5.hex_c3.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (rfShift)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedOfNatIso)
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

theorem WeilConjectures.Homological.rightDerivedOfNatIso_rfShift [EnoughInjectives A] {F F' : A ⥤ B} [F.Additive] [F'.Additive]
    (a : F ≅ F') (K : DerivedCategory.Plus A) :
    (rightDerivedOfNatIso a).hom.app (K⟦(1 : ℤ)⟧) ≫ (rfShift F').app K =
      (rfShift F).app K ≫ ((rightDerivedOfNatIso a).hom.app K)⟦(1 : ℤ)⟧' := by sorry
