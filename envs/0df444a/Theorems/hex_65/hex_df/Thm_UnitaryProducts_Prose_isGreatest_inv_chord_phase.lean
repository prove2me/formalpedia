-- Prove2me | Theorems.hex_65.hex_df.Thm_UnitaryProducts_Prose_isGreatest_inv_chord_phase
-- name    : UnitaryProducts.Prose.isGreatest_inv_chord_phase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:36.389293+00:00
-- url     : https://prove2.me/theorems/65dfc53a-44d1-5a95-b225-d3f24edfbdc2
-- title:
--   Prose: is Greatest inv chord phase
-- statement:
--   Section 4, the scalar maximum over the phase interval in the resolvent display.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L203-L229
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L203-L229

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

theorem UnitaryProducts.Prose.isGreatest_inv_chord_phase {w u : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun φ : ℝ ↦ ‖(1 + u • (Complex.exp ((φ : ℂ) * I) - 1))⁻¹‖) ''
      Icc (-w / 2) (w / 2))
      (Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹ := by sorry
