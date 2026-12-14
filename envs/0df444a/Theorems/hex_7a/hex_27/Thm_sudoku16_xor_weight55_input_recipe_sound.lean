-- Prove2me | Theorems.hex_7a.hex_27.Thm_sudoku16_xor_weight55_input_recipe_sound
-- name    : sudoku16_xor_weight55_input_recipe_sound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:53:34.228838+00:00
-- url     : https://prove2.me/theorems/7a272ae0-9622-5cd1-b1ed-47149243bfff
-- title:
--   Soundness of the three geometric input rules for weight 55
-- statement:
--   Any assignment satisfying the weight-55 trace CNF satisfies each bitmask clause whose geometric recipe passes the public checker. The three recipes certify translated hits, panel-capacity exclusions, and exclusions from all admissible five-cell panel shapes.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe

theorem sudoku16_xor_weight55_input_recipe_sound (kind k u c : Nat) (ok : Xor55Public.valid kind k u c = true) (a : Nat → Bool) (model : Weight55CNF.formula.Sat a) : FastRUP.Sat a c := by sorry
