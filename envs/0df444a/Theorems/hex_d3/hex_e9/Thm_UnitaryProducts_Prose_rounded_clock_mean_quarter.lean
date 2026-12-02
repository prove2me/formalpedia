-- Prove2me | Theorems.hex_d3.hex_e9.Thm_UnitaryProducts_Prose_rounded_clock_mean_quarter
-- name    : UnitaryProducts.Prose.rounded_clock_mean_quarter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:00.403181+00:00
-- url     : https://prove2.me/theorems/d3e94d15-cfce-51bd-bb89-57fe0bb4f4ea
-- title:
--   Prose: rounded clock mean quarter
-- statement:
--   Section 1, rounded-clock Duhamel paragraph: the mean of `|t-q(t)|` on an
--   integer time interval is exactly `1/4`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L40-L48
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L40-L48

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

theorem UnitaryProducts.Prose.rounded_clock_mean_quarter {T : ℕ} (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, |t - (⌊t + 1 / 2⌋ : ℝ)|) / T = 1 / 4 := by sorry
