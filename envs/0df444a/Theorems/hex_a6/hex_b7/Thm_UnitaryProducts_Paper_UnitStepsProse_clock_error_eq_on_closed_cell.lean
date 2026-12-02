-- Prove2me | Theorems.hex_a6.hex_b7.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_error_eq_on_closed_cell
-- name    : UnitaryProducts.Paper.UnitStepsProse.clock_error_eq_on_closed_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:00.214753+00:00
-- url     : https://prove2.me/theorems/a6b73d82-db11-5e9a-b5c6-7f7d6a13c31b
-- title:
--   Unit Steps Prose: clock error eq on closed cell
-- statement:
--   Section 4, cell integral calculation (sec4a-6): on a closed cell the distance to the
--   rounded clock equals the distance to the center, including both ties.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/RoundedClockQuarter.lean#L87-L103
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/RoundedClockQuarter.lean#L87-L103

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set MeasureTheory Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitStepsProse
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.Paper.UnitStepsProse

theorem UnitaryProducts.Paper.UnitStepsProse.clock_error_eq_on_closed_cell {x : ℝ} (j : ℤ)
    (hx : |x - j| ≤ 1 / 2) : |(clock x : ℝ) - x| = |x - j| := by sorry
