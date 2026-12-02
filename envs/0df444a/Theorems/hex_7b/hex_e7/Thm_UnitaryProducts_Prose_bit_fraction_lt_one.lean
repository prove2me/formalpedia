-- Prove2me | Theorems.hex_7b.hex_e7.Thm_UnitaryProducts_Prose_bit_fraction_lt_one
-- name    : UnitaryProducts.Prose.bit_fraction_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:01.316207+00:00
-- url     : https://prove2.me/theorems/7be7773f-5293-5b2f-ae74-d0ac1c4bf03a
-- title:
--   Prose: bit fraction lt one
-- statement:
--   Section 3, bit-truncation proof: the discarded fractional part is less than one.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L59-L61
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L59-L61

module
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
set_option autoImplicit true
@[expose] public section
public section
open Real Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.bit_fraction_lt_one (k : ℕ) (x : ℝ) :
    (2 : ℝ) ^ k * |x| - (⌊(2 : ℝ) ^ k * |x|⌋ : ℝ) < 1 := by sorry
