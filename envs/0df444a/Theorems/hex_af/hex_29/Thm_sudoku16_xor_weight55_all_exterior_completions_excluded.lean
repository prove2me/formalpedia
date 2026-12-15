-- Prove2me | Theorems.hex_af.hex_29.Thm_sudoku16_xor_weight55_all_exterior_completions_excluded
-- name    : sudoku16_xor_weight55_all_exterior_completions_excluded
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:49:14.726857+00:00
-- url     : https://prove2.me/theorems/af29a6e3-18d6-5d4a-b6b0-a1d3b02584e1
-- title:
--   No listed weight-55 exterior layout extends to a core model
-- statement:
--   Each of the 397 exterior layouts is incompatible with every possible filling of the heavy panel in a model of the 16,854 weight-55 core clauses.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_08.hex_86.Def_sudoku16_xor_weight55_exterior_catalogue

theorem sudoku16_xor_weight55_all_exterior_completions_excluded : ∀ a : Nat → Bool, (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) → ∀ t : Fin 397, ¬ Weight55Exterior.Agrees a t := by sorry
