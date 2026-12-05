-- Prove2me | Theorems.hex_7e.hex_70.Thm_WeilConjectures_Homological_ShiftStep_ofCommShift_comp
-- name    : WeilConjectures.Homological.ShiftStep.ofCommShift_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:20.323639+00:00
-- url     : https://prove2.me/theorems/7e7040b9-e4c8-5533-9b29-d8f870e0df2b
-- title:
--   The step of a composite of functors commuting with shifts
-- statement:
--   For $\Phi$, $\Psi$ commuting with shifts, the step of $\Phi\Psi$ is the composite of their steps.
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

theorem WeilConjectures.Homological.ShiftStep.ofCommShift_comp (Φ : 𝒞 ⥤ 𝒟) (Ψ : 𝒟 ⥤ ℰ) [Φ.CommShift ℤ] [Ψ.CommShift ℤ] :
    ofCommShift (Φ ⋙ Ψ) = (ofCommShift Φ).comp (ofCommShift Ψ) := by sorry
