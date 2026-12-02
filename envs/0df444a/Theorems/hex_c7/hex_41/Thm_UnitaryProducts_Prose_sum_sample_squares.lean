-- Prove2me | Theorems.hex_c7.hex_41.Thm_UnitaryProducts_Prose_sum_sample_squares
-- name    : UnitaryProducts.Prose.sum_sample_squares
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:08.82253+00:00
-- url     : https://prove2.me/theorems/c741ec36-6b7c-5c67-b798-a0f24a5ffca0
-- title:
--   Prose: sum sample squares
-- statement:
--   Section 4, quadratic example: the raw sum of sample squares used in the exponent.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L73-L80
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L73-L80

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

theorem UnitaryProducts.Prose.sum_sample_squares (T : ℕ) :
    (∑ j ∈ Finset.range T, (j : ℝ) ^ 2) =
      ((T : ℝ) - 1) * T * (2 * T - 1) / 6 := by sorry
