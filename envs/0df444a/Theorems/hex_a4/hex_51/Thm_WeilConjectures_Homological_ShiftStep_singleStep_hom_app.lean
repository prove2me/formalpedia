-- Prove2me | Theorems.hex_a4.hex_51.Thm_WeilConjectures_Homological_ShiftStep_singleStep_hom_app
-- name    : WeilConjectures.Homological.ShiftStep.singleStep_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:10:04.045637+00:00
-- url     : https://prove2.me/theorems/a4512337-521a-52c1-be70-e8b7994ae774
-- title:
--   Components of the one-step shifted identification
-- statement:
--   For an invertible step $\sigma$, $i,q\in\mathbb Z$ and $N$, the component of `singleStep σ i q` at $N$ is $H^q\Phi$ of $N[-i]\cong(N[-(i+1)])[1]$, followed by $H^q(\sigma)$ and the shift identification $H^q(X[1])\cong H^{q+1}(X)$.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_ec.Def_WeilConjectures_Homological_ShiftStep_SingleStep

open WeilConjectures
open WeilConjectures.Homological
open ShiftStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {Φ Ψ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}

theorem WeilConjectures.Homological.ShiftStep.singleStep_hom_app (σ : ShiftStep Φ) [IsIso σ] (i q : ℤ) (N : A) :
    (σ.singleStep i q).hom.app N =
      (DerivedCategory.Plus.homologyFunctor B q).map (Φ.map
          (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N)) ≫
        (DerivedCategory.Plus.homologyFunctor B q).map
          (σ.app ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) ≫
        ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso 1 q (q + 1) (by omega)).hom.app
          (Φ.obj ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) := by sorry
