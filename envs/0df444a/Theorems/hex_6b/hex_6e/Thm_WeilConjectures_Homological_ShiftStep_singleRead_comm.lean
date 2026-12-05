-- Prove2me | Theorems.hex_6b.hex_6e.Thm_WeilConjectures_Homological_ShiftStep_singleRead_comm
-- name    : WeilConjectures.Homological.ShiftStep.singleRead_comm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:10:29.291068+00:00
-- url     : https://prove2.me/theorems/6b6e5c2a-c313-42f8-b9b6-303107be4046
-- title:
--   Naturality of the shifted reading for invertible steps
-- statement:
--   Let $\Phi$, $\Psi$ have invertible shift steps $\sigma_\Phi$, $\sigma_\Psi$, $N\in\mathcal A$ and maps $f_i:\Phi(N[-i])\to\Psi(N[-i])$ compatible with the steps. Then for all $n,m$, $H^{n+m}(f_n)$ followed by the reading of $\sigma_\Psi$ equals the reading of $\sigma_\Phi$ followed by $H^m(f_0)$.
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

theorem WeilConjectures.Homological.ShiftStep.singleRead_comm (σΦ : ShiftStep Φ) (σΨ : ShiftStep Ψ) [IsIso σΦ] [IsIso σΨ] (N : A)
    (f : ∀ i : ℤ, Φ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N) ⟶
      Ψ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N))
    (h : ∀ n : ℕ, CompatAt σΦ σΨ ((DerivedCategory.Plus.singleFunctor A ((n : ℤ) + 1)).obj N)
      (Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
          (by omega)).hom.app N) ≫ f n ≫
        Ψ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
          (by omega)).inv.app N))
      (f ((n : ℤ) + 1)))
    (n m : ℕ) :
    (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ))).map (f n) ≫
        (σΨ.singleRead n m).hom.app N =
      (σΦ.singleRead n m).hom.app N ≫ (DerivedCategory.Plus.homologyFunctor B (m : ℤ)).map (f 0) := by sorry
