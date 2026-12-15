-- Prove2me | Theorems.hex_7c.hex_1c.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_forced
-- name    : sudoku16_xor_weight55_exterior_cell_exclusions_forced
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:56:14.750983+00:00
-- url     : https://prove2.me/theorems/7c1ceac8-0648-5ba6-8367-86c056328e47
-- title:
--   Twenty-nine local placements excluded by the exterior clauses
-- statement:
--   Every model of the 18,003 exterior clauses avoids four specified single cells and 25 specified pairs of occupied cells. Each pair lies within one exterior panel.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_36.hex_a6.Def_sudoku16_xor_weight55_exterior_cell_exclusions

theorem sudoku16_xor_weight55_exterior_cell_exclusions_forced : ∀ a : Nat → Bool, Weight55Exterior.Model a → ∀ i : Fin 29, ExteriorCellExclusions.Excludes a i.val := by sorry
