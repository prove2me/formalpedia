-- Prove2me | Theorems.hex_63.hex_e3.Thm_WeilConjectures_Homological_ShiftStep_compatAt_eqToHom
-- name    : WeilConjectures.Homological.ShiftStep.compatAt_eqToHom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:59:00.52976+00:00
-- url     : https://prove2.me/theorems/63e3b05e-6091-5209-9758-a70dd8d879d1
-- title:
--   Compatibility at an object of transports along equal indices
-- statement:
--   For a family of functors $F_i$ with shift steps $\sigma_i$, $i=i'$, a diagram $E$ and an object $x$, the transports along the equalities $E[1]\circ F_i=E[1]\circ F_{i'}$ and $E\circ F_i=E\circ F_{i'}$ are compatible (`CompatAt`) with $\sigma_i$, $\sigma_{i'}$ at $E(x)$.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayDom

theorem WeilConjectures.Homological.ShiftStep.compatAt_eqToHom {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {ι : Type*} {D : Type*} [Category* D] (F : ι → (𝒞 ⥤ 𝒟)) (σ : ∀ i, ShiftStep (F i)) {i i' : ι} (h : i = i')
    (E : D ⥤ 𝒞) (x : D) (h1 : (E ⋙ shiftFunctor 𝒞 (1 : ℤ)) ⋙ F i = (E ⋙ shiftFunctor 𝒞 (1 : ℤ)) ⋙ F i')
    (h0 : E ⋙ F i = E ⋙ F i') :
    ShiftStep.CompatAt (σ i) (σ i') (E.obj x) ((eqToHom h1).app x) ((eqToHom h0).app x) := by sorry
