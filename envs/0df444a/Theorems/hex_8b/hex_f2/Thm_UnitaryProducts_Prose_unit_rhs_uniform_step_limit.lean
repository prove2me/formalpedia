-- Prove2me | Theorems.hex_8b.hex_f2.Thm_UnitaryProducts_Prose_unit_rhs_uniform_step_limit
-- name    : UnitaryProducts.Prose.unit_rhs_uniform_step_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:37:05.571477+00:00
-- url     : https://prove2.me/theorems/8bf23a6b-3448-56ad-a36e-5fe554fa6e00
-- title:
--   Prose: unit rhs uniform step limit
-- statement:
--   Section 5, uniform-in-time vanishing of the scalar comparison bound with step length.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L245-L264
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L245-L264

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

theorem UnitaryProducts.Prose.unit_rhs_uniform_step_limit {A B h : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h) :
    ∀ ε > 0, ∃ δ > 0, ∀ T N : ℝ, 0 < T → 2 ≤ N → T / N < δ →
      T / N ^ 2 * (A * h + B * T * h ^ 2 / N) < ε := by sorry
