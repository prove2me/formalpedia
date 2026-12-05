-- Prove2me | Theorems.hex_81.hex_5b.Thm_WeilConjectures_Homological_rightDerivedPostExactNatIso_shiftCompat
-- name    : WeilConjectures.Homological.rightDerivedPostExactNatIso_shiftCompat
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:24:32.675231+00:00
-- url     : https://prove2.me/theorems/815bdc2f-2809-5bb2-9baf-83d2b362f528
-- title:
--   The isomorphism $R(G\circ F)\cong G^+\circ RF$ for an exact $G$ is compatible with the shift step
-- statement:
--   For an additive $F$ and an exact $G$, the isomorphism $R(F\Rightarrow G)\cong G^+\circ RF$ (`rightDerivedPostExactNatIso`) is compatible with the steps of $R(GF)$ and of $RF$ followed by $G^+$.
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
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedPostExactNatIso)
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B]

theorem WeilConjectures.Homological.rightDerivedPostExactNatIso_shiftCompat (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    ShiftStep.Compat (rfShift (F ⋙ G)) (ShiftStep.comp (rfShift F) (ShiftStep.ofCommShift (pullPlus G)))
      (rightDerivedPostExactNatIso F G).hom := by sorry
