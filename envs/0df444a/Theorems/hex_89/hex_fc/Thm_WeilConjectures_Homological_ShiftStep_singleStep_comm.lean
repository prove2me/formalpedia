-- Prove2me | Theorems.hex_89.hex_fc.Thm_WeilConjectures_Homological_ShiftStep_singleStep_comm
-- name    : WeilConjectures.Homological.ShiftStep.singleStep_comm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:10:04.29896+00:00
-- url     : https://prove2.me/theorems/89fcf3ee-e393-5513-84fc-626a96fce2eb
-- title:
--   Naturality of the one-step shifted identification
-- statement:
--   With $\sigma_\Phi$, $\sigma_\Psi$ invertible and maps $f_i$ compatible with the steps, $H^k(f_i)$ followed by `singleStep` of $\sigma_\Psi$ in degrees $(i,k)$ equals `singleStep` of $\sigma_\Phi$ followed by $H^{k+1}(f_{i+1})$; here `singleStep σ i k` is the identification $H^k\Phi(N[-i])\cong H^{k+1}\Phi(N[-(i+1)])$.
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

theorem WeilConjectures.Homological.ShiftStep.singleStep_comm (σΦ : ShiftStep Φ) (σΨ : ShiftStep Ψ) [IsIso σΦ] [IsIso σΨ] (N : A)
    (f : ∀ i : ℤ, Φ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N) ⟶
      Ψ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N)) (i k : ℤ)
    (h : CompatAt σΦ σΨ ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)
      (Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).hom.app N) ≫ f i ≫
        Ψ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N))
      (f (i + 1))) :
    (DerivedCategory.Plus.homologyFunctor B k).map (f i) ≫ (σΨ.singleStep i k).hom.app N =
      (σΦ.singleStep i k).hom.app N ≫ (DerivedCategory.Plus.homologyFunctor B (k + 1)).map (f (i + 1)) := by sorry
