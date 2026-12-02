-- Prove2me | Theorems.hex_a3.hex_dd.Thm_UnitaryProducts_Prose_rounded_residual_of_remainder
-- name    : UnitaryProducts.Prose.rounded_residual_of_remainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:26.182536+00:00
-- url     : https://prove2.me/theorems/a3ddc0f9-e9e1-53ab-9a11-e9d98ecb1319
-- title:
--   Prose: rounded residual of remainder
-- statement:
--   Substitute the corrector equation into the five-term expansion.
--   The final term records a discrepancy between the sampling and freezing points;
--   it vanishes when they agree, as in the proof of Lemma A.1.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualAlgebra.lean#L49-L60
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualAlgebra.lean#L49-L60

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

theorem UnitaryProducts.Prose.rounded_residual_of_remainder (K K₀ G D Y Yd J : 𝕄) (τ : ℝ)
    (hrem : K - K₀ - τ • D = J)
    (hode : Yd + I • (G * Y - Y * G) = τ • D) :
    K - K₀ - Yd - I • (K * Y - Y * K₀) =
      J - I • ((K - G) * Y) + I • (Y * (K₀ - G)) := by sorry
