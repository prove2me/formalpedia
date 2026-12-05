-- Prove2me | Theorems.hex_76.hex_c4.Thm_WeilConjectures_Homological_ShiftStep_comp_app
-- name    : WeilConjectures.Homological.ShiftStep.comp_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:14.959338+00:00
-- url     : https://prove2.me/theorems/76c428af-a42f-58b2-9ca6-9390149f353c
-- title:
--   Component of a composite step
-- statement:
--   For steps $\sigma$ of $\Phi$ and $\sigma'$ of $\Psi$, the component of the composite step at $K$ is $\Psi(\sigma_K)$ followed by $\sigma'_{\Phi K}$.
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

theorem WeilConjectures.Homological.ShiftStep.comp_app {Φ : 𝒞 ⥤ 𝒟} {Ψ : 𝒟 ⥤ ℰ} (σ : ShiftStep Φ) (σ' : ShiftStep Ψ) (K : 𝒞) :
    (σ.comp σ').app K = Ψ.map (σ.app K) ≫ σ'.app (Φ.obj K) := by sorry
