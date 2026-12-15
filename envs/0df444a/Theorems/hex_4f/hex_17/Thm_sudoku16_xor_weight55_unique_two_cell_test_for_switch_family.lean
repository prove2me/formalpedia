-- Prove2me | Theorems.hex_4f.hex_17.Thm_sudoku16_xor_weight55_unique_two_cell_test_for_switch_family
-- name    : sudoku16_xor_weight55_unique_two_cell_test_for_switch_family
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:50:24.090371+00:00
-- url     : https://prove2.me/theorems/4f1718a2-fa67-59ee-87ee-e5f390e6a0b4
-- title:
--   The unique two-cell test for the 48 switch-family catalogue entries
-- statement:
--   Among the 397 exterior catalogue entries, the only conjunction of two specified cell values that selects the 48-member family is that coordinates 61 and 126 are both true, up to order. Repeated coordinates and both signs are included.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_33.hex_89.Def_sudoku16_xor_weight55_eight_cell_switch_family

theorem sudoku16_xor_weight55_unique_two_cell_test_for_switch_family : ∀ (x y : Fin 256) (b c : Bool),
    (∀ t : Fin 397, Weight55Switch.Anchored (Weight55Exterior.layout t) ↔
       Weight55Exterior.layout t x.val = b ∧ Weight55Exterior.layout t y.val = c) ↔
    (x = 61 ∧ y = 126 ∧ b = true ∧ c = true) ∨ (x = 126 ∧ y = 61 ∧ b = true ∧ c = true) := by sorry
