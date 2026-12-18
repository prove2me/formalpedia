-- Prove2me | Theorems.hex_d4.hex_b9.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_residual_obligation
-- name    : sudoku16_xor_weight55_exterior_cell_exclusions_residual_obligation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:09:49.069932+00:00
-- url     : https://prove2.me/theorems/d4b901bd-e043-5fd4-810d-ed1c9c43f156
-- title:
--   The remaining within-panel cell exclusions in the residual exterior
-- statement:
--   In the residual branch, the exterior clauses force avoidance of eight listed single cells and 219 specified occupied pairs inside individual exterior panels.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_36.hex_a6.Def_sudoku16_xor_weight55_exterior_cell_exclusions

theorem sudoku16_xor_weight55_exterior_cell_exclusions_residual_obligation : ∀ a : Nat → Bool, Weight55Exterior.Model a → ¬ Weight55Switch.Anchored a → ExteriorCellExclusions.Remaining a := by sorry
