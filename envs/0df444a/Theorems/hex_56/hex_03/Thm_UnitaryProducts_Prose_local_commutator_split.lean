-- Prove2me | Theorems.hex_56.hex_03.Thm_UnitaryProducts_Prose_local_commutator_split
-- name    : UnitaryProducts.Prose.local_commutator_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:43.713625+00:00
-- url     : https://prove2.me/theorems/5603b571-5e03-5b5d-9bd0-6b0797a6a1ad
-- title:
--   Prose: local commutator split
-- statement:
--   Separate the frozen commutator from the changing Hamiltonian.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualAlgebra.lean#L26-L29
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualAlgebra.lean#L26-L29

module
public import Mathlib
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.local_commutator_split (K K₀ Y : 𝕄) :
    K * Y - Y * K₀ = (K₀ * Y - Y * K₀) + (K - K₀) * Y := by sorry
