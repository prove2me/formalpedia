-- Prove2me | Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self
-- name    : UnitaryProducts.star_evol_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:08.317032+00:00
-- url     : https://prove2.me/theorems/c9105169-b189-5306-a85c-82732c650176
-- title:
--   Unitary Products: star evol mul self
-- statement:
--   `(e^{-iuG})⋆ e^{-iuG} = 1` for Hermitian `G`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L427-L429
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L427-L429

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

theorem UnitaryProducts.star_evol_mul_self {G : 𝕄} (hG : G.IsHermitian) (u : ℝ) :
    star (evol G u) * evol G u = 1 := by sorry
