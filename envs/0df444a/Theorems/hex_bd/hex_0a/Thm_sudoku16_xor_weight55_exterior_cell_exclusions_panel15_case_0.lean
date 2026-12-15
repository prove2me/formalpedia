-- Prove2me | Theorems.hex_bd.hex_0a.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_0
-- name    : sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_0
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:57:43.669242+00:00
-- url     : https://prove2.me/theorems/bd0a9d9c-e225-55a9-8295-6fe55bfb5e26
-- title:
--   Exterior catalogue key from local exclusions, panel 15 case 0
-- statement:
--   For exterior assignments satisfying the 256 local exclusions and having cells 195 and 199 equal to 0 and 0, respectively, one of the 397 eight-panel catalogue keys agrees.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_36.hex_a6.Def_sudoku16_xor_weight55_exterior_cell_exclusions

theorem sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_0 : ∀ a : Nat → Bool, Weight55Exterior.Model a → ExteriorCellExclusions.All a → ExteriorCellExclusions.cube a 0 → ∃ t : Fin 397, ExteriorKeys.Matches a t := by sorry
