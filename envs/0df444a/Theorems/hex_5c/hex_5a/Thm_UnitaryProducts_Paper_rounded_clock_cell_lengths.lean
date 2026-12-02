-- Prove2me | Theorems.hex_5c.hex_5a.Thm_UnitaryProducts_Paper_rounded_clock_cell_lengths
-- name    : UnitaryProducts.Paper.rounded_clock_cell_lengths
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:33:34.235868+00:00
-- url     : https://prove2.me/theorems/5c5aad37-49cc-50f9-b13f-0ca9ee6b00a7
-- title:
--   Paper: rounded clock cell lengths
-- statement:
--   The normalized-time cell lengths in the explanation of (2.5) (`eq:rounded`): $1/(2N)$ at
--   $j=0,N$ and $1/N$ at $0<j<N$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L73-L77
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L73-L77

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.rounded_clock_cell_lengths (N : ℕ) :
    roundedClockDuration 1 N 0 = 1/(2*N) ∧
    roundedClockDuration 1 N N = 1/(2*N) ∧
    ∀ j, 0 < j → j < N → roundedClockDuration 1 N j = 1/N := by sorry
