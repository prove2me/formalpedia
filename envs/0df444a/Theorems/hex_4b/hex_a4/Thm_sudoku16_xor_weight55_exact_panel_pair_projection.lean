-- Prove2me | Theorems.hex_4b.hex_a4.Thm_sudoku16_xor_weight55_exact_panel_pair_projection
-- name    : sudoku16_xor_weight55_exact_panel_pair_projection
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:26:06.264465+00:00
-- url     : https://prove2.me/theorems/4ba40524-18f8-5832-b0cc-0844c99f8e39
-- title:
--   Exact two-panel projection of a 2,123-clause XOR Sudoku subsystem
-- statement:
--   Every core model satisfies the selected subsystem. Among its models the joint projection onto the two designated panels is exactly the Cartesian square of the 28 listed words.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns
import Definitions.hex_e0.hex_a1.Def_sudoku16_xor_weight55_panel_projection_subsystem

theorem sudoku16_xor_weight55_exact_panel_pair_projection : (∀ a : Nat → Bool, (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) → Weight55Projection.Model a) ∧ (∀ u v : Fin 65536, (∃ a : Nat → Bool, Weight55Projection.Model a ∧ Weight55Panels.Matches a 7 u.val ∧ Weight55Panels.Matches a 13 v.val) ↔ u.val ∈ Weight55Panels.patterns ∧ v.val ∈ Weight55Panels.patterns) := by sorry
