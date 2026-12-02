-- Prove2me | Theorems.hex_a9.hex_ba.Thm_UnitaryProducts_Prose_chord_arctan_antiderivative
-- name    : UnitaryProducts.Prose.chord_arctan_antiderivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:16.848945+00:00
-- url     : https://prove2.me/theorems/a9ba2eb6-29cd-5873-8b9c-b61391423626
-- title:
--   Prose: chord arctan antiderivative
-- statement:
--   Auxiliary antiderivative for the first standard integral in Lemma A.2,
--   in the variable `v=2u-1`. This formula assumes positive width; the integral theorem
--   `walk_slope_quadrature_with_zero` also covers zero width.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L110-L125
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ChainSteps.lean#L110-L125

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

theorem UnitaryProducts.Prose.chord_arctan_antiderivative {w : ℝ} (hw0 : 0 < w) (hw : w < 2 * π) (v : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ Real.arctan (v * Real.tan (w / 4)) /
        (Real.sin (w / 4) * Real.cos (w / 4)))
      (1 / (Real.cos (w / 4) ^ 2 + Real.sin (w / 4) ^ 2 * v ^ 2)) v := by sorry
