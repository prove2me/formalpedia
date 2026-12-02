-- Prove2me | Theorems.hex_83.hex_13.Thm_UnitaryProducts_Prose_chord_square_antitone
-- name    : UnitaryProducts.Prose.chord_square_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:31.743625+00:00
-- url     : https://prove2.me/theorems/83130f1d-0f41-59a4-95dc-866645712b8d
-- title:
--   Prose: chord square antitone
-- statement:
--   Section 4, the scalar chord square is decreasing with the absolute angle on `[0,π]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L193-L200
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L193-L200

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

theorem UnitaryProducts.Prose.chord_square_antitone {u φ ψ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ) (hψ : ψ ≤ π) :
    1 - 4 * u * (1 - u) * Real.sin (ψ / 2) ^ 2 ≤
      1 - 4 * u * (1 - u) * Real.sin (φ / 2) ^ 2 := by sorry
