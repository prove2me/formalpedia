-- Prove2me | Theorems.hex_83.hex_ee.Thm_WeilConjectures_Homological_ShiftStep_singleRead_comp_concentrated
-- name    : WeilConjectures.Homological.ShiftStep.singleRead_comp_concentrated
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:56:49.112331+00:00
-- url     : https://prove2.me/theorems/83ee7805-b65b-517f-a916-2b0506a47537
-- title:
--   Reading of a composite step through a concentrated intermediate image
-- statement:
--   With the notation of `ShiftStep.conc_core`, the reading of $\sigma_\Psi$ at $H^n\Lambda(A[-n])$ followed by $H^m\Psi$ of the reading of $\sigma_\Lambda$ placed in degree $0$ equals the reading of the composite step followed by $H^m\Psi$ of the truncation.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_15.Def_WeilConjectures_Homological_ShiftStep_IsIsoRfShift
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
variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A'] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]

theorem WeilConjectures.Homological.ShiftStep.singleRead_comp_concentrated {Λ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus A'}
    {Ψ : DerivedCategory.Plus A' ⥤ DerivedCategory.Plus B} (σΛ : ShiftStep Λ) (σΨ : ShiftStep Ψ) [IsIso σΛ]
    [IsIso σΨ] (N : A)
    (hB : ∀ i : ℕ, (Λ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N)).IsLE (i : ℤ))
    (c : ∀ i : ℕ, Λ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N) ⟶
      (DerivedCategory.Plus.singleFunctor A' i).obj
        ((DerivedCategory.Plus.homologyFunctor A' i).obj (Λ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N))))
    (hc : ∀ i : ℕ, (DerivedCategory.Plus.homologyFunctor A' i).map (c i) ≫
      (sH (i : ℤ) : _ ≅ 𝟭 A').hom.app
        ((DerivedCategory.Plus.homologyFunctor A' i).obj (Λ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N))) =
      𝟙 _)
    (n m : ℕ) :
    (DerivedCategory.Plus.homologyFunctor B ((n : ℤ) + (m : ℤ))).map (Ψ.map (c n)) ≫
        (σΨ.singleRead n m).hom.app
          ((DerivedCategory.Plus.homologyFunctor A' n).obj (Λ.obj ((DerivedCategory.Plus.singleFunctor A n).obj N))) ≫
        (DerivedCategory.Plus.homologyFunctor B (m : ℤ)).map
          (Ψ.map ((DerivedCategory.Plus.singleFunctor A' 0).map ((σΛ.singleRead n 0).hom.app N))) =
      ((σΛ.comp σΨ).singleRead n m).hom.app N ≫
        (DerivedCategory.Plus.homologyFunctor B (m : ℤ)).map (Ψ.map (c 0)) := by sorry
