-- Prove2me | Theorems.hex_d8.hex_e9.Thm_UnitaryProducts_Prose_isGreatest_inv_chord_phase_radius
-- name    : UnitaryProducts.Prose.isGreatest_inv_chord_phase_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:47.783247+00:00
-- url     : https://prove2.me/theorems/d8e95662-5a07-5cd6-a204-bfdf3a9d31a5
-- title:
--   Prose: is Greatest inv chord phase radius
-- statement:
--   Section 4, the last maximum in the resolvent display is exactly `1/r_u`.
--   Changing the sign of the phase does not change its symmetric allowed interval.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L382-L388
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L382-L388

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

theorem UnitaryProducts.Prose.isGreatest_inv_chord_phase_radius {w u : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun φ : ℝ ↦ ‖(1 + u • (Complex.exp ((φ : ℂ) * I) - 1))⁻¹‖) ''
      Icc (-w / 2) (w / 2))
      (1 / ‖1 + u • (Complex.exp (((w / 2 : ℝ) : ℂ) * I) - 1)‖) := by sorry
