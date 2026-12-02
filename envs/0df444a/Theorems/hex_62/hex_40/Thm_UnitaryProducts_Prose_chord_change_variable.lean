-- Prove2me | Theorems.hex_62.hex_40.Thm_UnitaryProducts_Prose_chord_change_variable
-- name    : UnitaryProducts.Prose.chord_change_variable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:15.267652+00:00
-- url     : https://prove2.me/theorems/62401e30-889c-508d-8fed-0140fce680d2
-- title:
--   Prose: chord change variable
-- statement:
--   Section 4, Lemma A.2 (`lem:walk-log`) proof: `v=2u-1` contributes the Jacobian factor `1/2`
--   and changes the integration interval from `[0,1]` to `[-1,1]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L99-L105
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L99-L105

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

theorem UnitaryProducts.Prose.chord_change_variable (f : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..1, f (2 * u - 1)) =
      (1 / 2 : ℝ) * ∫ v in (-1 : ℝ)..1, f v := by sorry
