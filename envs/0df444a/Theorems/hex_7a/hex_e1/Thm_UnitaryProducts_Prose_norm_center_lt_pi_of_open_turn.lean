-- Prove2me | Theorems.hex_7a.hex_e1.Thm_UnitaryProducts_Prose_norm_center_lt_pi_of_open_turn
-- name    : UnitaryProducts.Prose.norm_center_lt_pi_of_open_turn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:28.521468+00:00
-- url     : https://prove2.me/theorems/7ae17926-3724-529a-9c4f-e8d4a13ad302
-- title:
--   Prose: norm center lt pi of open turn
-- statement:
--   Section 4, uniqueness in an open turn: finite spectrum gives a strictly smaller
--   closed centered ball, although no uniform margin was assumed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L321-L336
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L321-L336

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.norm_center_lt_pi_of_open_turn {H : 𝕄} (hH : H.IsHermitian) {α : ℝ}
    (hev : ∀ i, hH.eigenvalues i ∈ Ioo α (α + 2 * π)) :
    ‖H - ((α + π : ℝ) : ℂ) • 1‖ < π := by sorry
