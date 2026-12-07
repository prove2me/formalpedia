-- Prove2me | Theorems.hex_bf.hex_1e.Thm_WeilConjectures_Homological_ShiftStep_conc_core
-- name    : WeilConjectures.Homological.ShiftStep.conc_core
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:26:44.665928+00:00
-- url     : https://prove2.me/theorems/bf1efd07-f9a1-5ec5-92f8-04d4074343c1
-- title:
--   Shifted reading of a composite step on a concentrated image
-- statement:
--   Let $\Lambda$, $\Psi$ be functors between derived categories with shift steps $\sigma_\Lambda$, $\sigma_\Psi$ and $A$ an object such that $\Lambda(A[-i])$ is concentrated in degrees $\le i$ for $i=n,0$. The reading `singleRead` of the composite step in degrees $(n,m)$ at $A$ equals $H^{n+m}\Psi$ of the truncation, followed by the reading of $\sigma_\Psi$ at $H^n\Lambda(A[-n])$, by $H^m\Psi$ of the reading of $\sigma_\Lambda$ placed in degree $0$, and by the inverse truncation (core identity, stated for the step $n+1$).
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.7, p. 357; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

theorem WeilConjectures.Homological.ShiftStep.conc_core {Λ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus A'} (σΛ : ShiftStep Λ) [IsIso σΛ]
    (N : A) (hB : ∀ i : ℕ, (Λ.obj ((𝐒 A i).obj N)).IsLE (i : ℤ))
    (c : ∀ i : ℕ, Λ.obj ((𝐒 A i).obj N) ⟶ (𝐒 A' i).obj ((𝐇 A' i).obj (Λ.obj ((𝐒 A i).obj N))))
    (hc : ∀ i : ℕ, (𝐇 A' i).map (c i) ≫
      (sH (i : ℤ) : _ ≅ 𝟭 A').hom.app ((𝐇 A' i).obj (Λ.obj ((𝐒 A i).obj N))) = 𝟙 _) (n : ℕ) :
    Λ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).hom.app N) ≫
        c n ≫ (𝐒 A' n).map ((σΛ.singleRead n 0).hom.app N) =
      σΛ.app ((𝐒 A ((n : ℤ) + 1)).obj N) ≫
        (c (n + 1) ≫ (𝐒 A' (n + 1)).map ((σΛ.singleRead (n + 1) 0).hom.app N))⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.Plus.singleFunctors A').shiftIso 1 (n : ℤ) ((n : ℤ) + 1) (by omega)).hom.app
          ((𝐇 A' ((0 : ℕ) : ℤ)).obj (Λ.obj ((𝐒 A 0).obj N))) := by sorry
