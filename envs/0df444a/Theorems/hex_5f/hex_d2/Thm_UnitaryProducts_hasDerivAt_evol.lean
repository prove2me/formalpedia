-- Prove2me | Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol
-- name    : UnitaryProducts.hasDerivAt_evol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:03.556151+00:00
-- url     : https://prove2.me/theorems/5fd206d6-cccf-5c39-ac43-4eeef10da20a
-- title:
--   Unitary Products: has Deriv At evol
-- statement:
--   $\frac{d}{du}e^{-iuG} = -iG\,e^{-iuG}$: Mathlib's `hasDerivAt_exp_smul_const'`, stated for
--   `evol`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L404-L406
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L404-L406

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.hasDerivAt_evol (G : 𝕄) (u : ℝ) :
    HasDerivAt (evol G) ((-I • G) * evol G u) u := by sorry
