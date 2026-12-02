-- Prove2me | Theorems.hex_cc.hex_0c.Thm_UnitaryProducts_Prose_norm_chord_endpoint_eq_sqrt
-- name    : UnitaryProducts.Prose.norm_chord_endpoint_eq_sqrt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:21.591778+00:00
-- url     : https://prove2.me/theorems/cc0c4e6a-efa3-56ec-9cc1-29a3d68e1037
-- title:
--   Prose: norm chord endpoint eq sqrt
-- statement:
--   Section 4, the endpoint chord has exactly the scalar radius used in the maximum display.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L370-L378
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L370-L378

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

theorem UnitaryProducts.Prose.norm_chord_endpoint_eq_sqrt (w u : ℝ) :
    ‖1 + u • (Complex.exp (((w / 2 : ℝ) : ℂ) * I) - 1)‖ =
      Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))) := by sorry
