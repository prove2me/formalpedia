-- Prove2me | Theorems.hex_4f.hex_a9.Thm_WeilConjectures_Homological_ShiftStep_Compat_leftUnitor
-- name    : WeilConjectures.Homological.ShiftStep.Compat.leftUnitor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:59:57.9897+00:00
-- url     : https://prove2.me/theorems/4fa95cf4-66af-5f40-be79-f9d967583de6
-- title:
--   The left unitor is compatible with steps
-- statement:
--   For a step $\sigma$ of $\Phi$, the left unitor $\mathrm{id}\circ\Phi\cong\Phi$ is compatible with (identity step)$\cdot\sigma$ and $\sigma$.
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

theorem WeilConjectures.Homological.ShiftStep.Compat.leftUnitor {Φ : 𝒞 ⥤ 𝒟} (σ : ShiftStep Φ) : Compat ((ShiftStep.id 𝒞).comp σ) σ (Functor.leftUnitor Φ).hom := by sorry
