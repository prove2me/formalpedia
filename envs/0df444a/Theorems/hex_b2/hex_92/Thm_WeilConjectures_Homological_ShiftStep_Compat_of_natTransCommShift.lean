-- Prove2me | Theorems.hex_b2.hex_92.Thm_WeilConjectures_Homological_ShiftStep_Compat_of_natTransCommShift
-- name    : WeilConjectures.Homological.ShiftStep.Compat.of_natTransCommShift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:59:58.948024+00:00
-- url     : https://prove2.me/theorems/b2920cb8-d06c-5256-ac2f-e5565e5a4bc2
-- title:
--   Transformations commuting with shifts are compatible with the induced steps
-- statement:
--   If $\Phi$, $\Psi$ commute with shifts and $\tau:\Phi\to\Psi$ commutes with shifts, then $\tau$ is compatible with the steps `ofCommShift Φ`, `ofCommShift Ψ`.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep

open WeilConjectures
open WeilConjectures.Homological
open ShiftStep
set_option autoImplicit false
open CategoryTheory
variable {𝒞 𝒟 ℰ ℱ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [Category* ℱ]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ] [HasShift ℱ ℤ]

theorem WeilConjectures.Homological.ShiftStep.Compat.of_natTransCommShift {Φ Ψ : 𝒞 ⥤ 𝒟} [Φ.CommShift ℤ] [Ψ.CommShift ℤ] (τ : Φ ⟶ Ψ) [NatTrans.CommShift τ ℤ] :
    Compat (ofCommShift Φ) (ofCommShift Ψ) τ := by sorry
