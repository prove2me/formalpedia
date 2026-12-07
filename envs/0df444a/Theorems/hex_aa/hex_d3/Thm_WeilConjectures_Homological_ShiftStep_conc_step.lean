-- Prove2me | Theorems.hex_aa.hex_d3.Thm_WeilConjectures_Homological_ShiftStep_conc_step
-- name    : WeilConjectures.Homological.ShiftStep.conc_step
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:26:44.158166+00:00
-- url     : https://prove2.me/theorems/aad33137-c978-5ab2-bc1b-194c7403f4d4
-- title:
--   The composite step on a concentrated image, one step
-- statement:
--   With the notation of `ShiftStep.conc_core`, the composite step $\sigma_\Lambda\circ\sigma_\Psi$ at $A[-(n+1)]$, followed by $\Psi$ of the truncation and the reading of $\sigma_\Lambda$, shifted by $1$, equals the corresponding composite of $\Psi$ of the truncation shifted and $\sigma_\Psi$.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_ec.Def_WeilConjectures_Homological_ShiftStep_SingleStep
import Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

open WeilConjectures
open WeilConjectures.Homological
open ShiftStep
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "𝐒" => DerivedCategory.Plus.singleFunctor
local notation "𝐇" => DerivedCategory.Plus.homologyFunctor
variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A'] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]

theorem WeilConjectures.Homological.ShiftStep.conc_step {Λ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus A'}
    {Ψ : DerivedCategory.Plus A' ⥤ DerivedCategory.Plus B} (σΛ : ShiftStep Λ) (σΨ : ShiftStep Ψ) [IsIso σΛ]
    [IsIso σΨ] (N : A) (hB : ∀ i : ℕ, (Λ.obj ((𝐒 A i).obj N)).IsLE (i : ℤ))
    (c : ∀ i : ℕ, Λ.obj ((𝐒 A i).obj N) ⟶ (𝐒 A' i).obj ((𝐇 A' i).obj (Λ.obj ((𝐒 A i).obj N))))
    (hc : ∀ i : ℕ, (𝐇 A' i).map (c i) ≫
      (sH (i : ℤ) : _ ≅ 𝟭 A').hom.app ((𝐇 A' i).obj (Λ.obj ((𝐒 A i).obj N))) = 𝟙 _) (n : ℕ) :
    (Λ ⋙ Ψ).map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1)
          (by omega)).hom.app N) ≫ Ψ.map (c n ≫ (𝐒 A' n).map ((σΛ.singleRead n 0).hom.app N)) ≫
        Ψ.map (((DerivedCategory.Plus.singleFunctors A').shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).inv.app
          ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N)))) ≫
        σΨ.app ((𝐒 A' ((n : ℤ) + 1)).obj ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N)))) =
      (σΛ.comp σΨ).app ((𝐒 A ((n : ℤ) + 1)).obj N) ≫
        (Ψ.map (c (n + 1) ≫ (𝐒 A' (n + 1)).map ((σΛ.singleRead (n + 1) 0).hom.app N)))⟦(1 : ℤ)⟧' := by sorry
