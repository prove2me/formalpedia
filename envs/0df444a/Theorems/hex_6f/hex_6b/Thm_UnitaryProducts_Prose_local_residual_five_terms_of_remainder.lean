-- Prove2me | Theorems.hex_6f.hex_6b.Thm_UnitaryProducts_Prose_local_residual_five_terms_of_remainder
-- name    : UnitaryProducts.Prose.local_residual_five_terms_of_remainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:50.633221+00:00
-- url     : https://prove2.me/theorems/6f6be370-7f13-5a4b-98e9-28f52744ce60
-- title:
--   Prose: local residual five terms of remainder
-- statement:
--   The five-term residual expansion needs only the verified Taylor remainder equality.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualAlgebra.lean#L39-L44
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualAlgebra.lean#L39-L44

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

theorem UnitaryProducts.Prose.local_residual_five_terms_of_remainder (K K₀ D Y Yd J : 𝕄) (τ : ℝ)
    (hrem : K - K₀ - τ • D = J) :
    K - K₀ - Yd - I • (K * Y - Y * K₀) =
      τ • D - Yd - I • (K₀ * Y - Y * K₀) + J - I • ((K - K₀) * Y) := by sorry
