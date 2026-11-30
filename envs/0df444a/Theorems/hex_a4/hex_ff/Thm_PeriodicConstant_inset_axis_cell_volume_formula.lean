-- Prove2me | Theorems.hex_a4.hex_ff.Thm_PeriodicConstant_inset_axis_cell_volume_formula
-- name    : PeriodicConstant.inset_axis_cell_volume_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:03.954123+00:00
-- url     : https://prove2.me/theorems/a4ff12dc-8f9a-4b76-bd1e-2a89e748641c
-- title:
--   PeriodicConstant.inset_axis_cell_volume_formula
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped ENNReal
open SpherePacking EuclideanSpace MeasureTheory Metric ZSpan Bornology Module
open scoped Pointwise
open PeriodicConstant
variable {d : ℕ}

theorem PeriodicConstant.inset_axis_cell_volume_formula (L r : ℝ) :
    volume (insetAxisAlignedCell (d := d) L r) = (ENNReal.ofReal (L - 2 * r)) ^ d := by sorry
