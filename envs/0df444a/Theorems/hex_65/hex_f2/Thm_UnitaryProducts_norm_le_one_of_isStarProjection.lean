-- Prove2me | Theorems.hex_65.hex_f2.Thm_UnitaryProducts_norm_le_one_of_isStarProjection
-- name    : UnitaryProducts.norm_le_one_of_isStarProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:24.763186+00:00
-- url     : https://prove2.me/theorems/65f25e91-1a58-5c11-923e-5caaebf9c217
-- title:
--   Unitary Products: norm le one of is Star Projection
-- statement:
--   An orthogonal projector has operator norm at most $1$ (by the C*-identity
--   $\|p\|^2=\|p^\dagger p\|=\|p\|$).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Adiabatic.lean#L32-L36
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Adiabatic.lean#L32-L36

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_le_one_of_isStarProjection {p : 𝕄} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by sorry
