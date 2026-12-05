-- Prove2me | Theorems.hex_a2.hex_d8.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_map
-- name    : WeilConjectures.Homological.ShiftStep.CompatAt.map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:38.041093+00:00
-- url     : https://prove2.me/theorems/a2d8909a-7ccd-549f-97bc-895dd45c57a3
-- title:
--   Compatibility with shift steps is preserved by applying a functor with a step
-- statement:
--   Let $\Phi,\Psi:\mathcal C\to\mathcal D$ have steps $\sigma,\sigma'$, $\Lambda:\mathcal D\to\mathcal E$ a step $\sigma_\Lambda$, and $f$, $g$ compatible with $\sigma$, $\sigma'$ at $K$. Then $\Lambda f$, $\Lambda g$ are compatible with the composite steps at $K$.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayDom

theorem WeilConjectures.Homological.ShiftStep.CompatAt.map {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ] [HasShift 𝒞 ℤ]
    [HasShift 𝒟 ℤ] [HasShift ℰ ℤ] {Φ Ψ : 𝒞 ⥤ 𝒟} {Λ : 𝒟 ⥤ ℰ} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ}
    (σΛ : ShiftStep Λ) {K : 𝒞} {f : Φ.obj (K⟦(1 : ℤ)⟧) ⟶ Ψ.obj (K⟦(1 : ℤ)⟧)} {g : Φ.obj K ⟶ Ψ.obj K}
    (h : ShiftStep.CompatAt σ σ' K f g) :
    ShiftStep.CompatAt (σ.comp σΛ) (σ'.comp σΛ) K (Λ.map f) (Λ.map g) := by sorry
