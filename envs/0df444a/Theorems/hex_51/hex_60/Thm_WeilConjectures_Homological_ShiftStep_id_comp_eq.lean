-- Prove2me | Theorems.hex_51.hex_60.Thm_WeilConjectures_Homological_ShiftStep_id_comp_eq
-- name    : WeilConjectures.Homological.ShiftStep.id_comp_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:59:21.457606+00:00
-- url     : https://prove2.me/theorems/516080d6-727e-57c2-ada4-be387c4b2b26
-- title:
--   The identity step is a left unit for composition of steps
-- statement:
--   For a shift step $\sigma$ of $\Phi$, the composite of the identity step with $\sigma$ is $\sigma$.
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

theorem WeilConjectures.Homological.ShiftStep.id_comp_eq {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {Φ : 𝒞 ⥤ 𝒟} (σ : ShiftStep Φ) : (ShiftStep.id 𝒞).comp σ = σ := by sorry
