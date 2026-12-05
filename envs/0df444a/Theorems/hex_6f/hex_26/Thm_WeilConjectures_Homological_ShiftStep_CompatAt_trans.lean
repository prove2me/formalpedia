-- Prove2me | Theorems.hex_6f.hex_26.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_trans
-- name    : WeilConjectures.Homological.ShiftStep.CompatAt.trans
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:06.525838+00:00
-- url     : https://prove2.me/theorems/6f2660dc-291d-5883-8ba7-0c1f1e74d25b
-- title:
--   Composites of maps compatible at an object are compatible
-- statement:
--   If $(f,g)$ is compatible with $\sigma$, $\sigma'$ at $K$ and $(f',g')$ with $\sigma'$, $\sigma''$, then $(ff',gg')$ is compatible with $\sigma$, $\sigma''$ at $K$.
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

theorem WeilConjectures.Homological.ShiftStep.CompatAt.trans {Φ Ψ Θ : 𝒞 ⥤ 𝒟} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ} {σ'' : ShiftStep Θ} {K : 𝒞}
    {f : Φ.obj (K⟦(1 : ℤ)⟧) ⟶ Ψ.obj (K⟦(1 : ℤ)⟧)} {g : Φ.obj K ⟶ Ψ.obj K}
    {f' : Ψ.obj (K⟦(1 : ℤ)⟧) ⟶ Θ.obj (K⟦(1 : ℤ)⟧)} {g' : Ψ.obj K ⟶ Θ.obj K}
    (h : CompatAt σ σ' K f g) (h' : CompatAt σ' σ'' K f' g') : CompatAt σ σ'' K (f ≫ f') (g ≫ g') := by sorry
