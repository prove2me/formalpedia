-- Prove2me | Theorems.hex_8f.hex_c9.Thm_sudoku16_xor_weight55_panel_7_pattern_restriction
-- name    : sudoku16_xor_weight55_panel_7_pattern_restriction
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:12:43.339596+00:00
-- url     : https://prove2.me/theorems/8fc9e9f7-2cb7-51ec-a0c4-369e5bb95cce
-- title:
--   Twenty-eight possible words in XOR Sudoku panel 7
-- statement:
--   Every Boolean model of the 16,854-clause weight-55 core agrees on all sixteen cells of panel 7 with one of the 28 displayed five-cell words.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns

theorem sudoku16_xor_weight55_panel_7_pattern_restriction : ∀ a : Nat → Bool, (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) → ∃ w ∈ Weight55Panels.patterns, Weight55Panels.Matches a 7 w := by sorry
