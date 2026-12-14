-- Prove2me | Theorems.hex_99.hex_9e.Thm_sudoku16_xor_weight55_subsystem_panel_restrictions
-- name    : sudoku16_xor_weight55_subsystem_panel_restrictions
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:23:35.070987+00:00
-- url     : https://prove2.me/theorems/999ebfa5-8e81-528a-bee7-3f245962a851
-- title:
--   Upper bound on the panel projection of the weight-55 subsystem
-- statement:
--   Every assignment satisfying the selected subsystem has one of the 28 displayed words on each of panels (1,3) and (3,1).
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns
import Definitions.hex_e0.hex_a1.Def_sudoku16_xor_weight55_panel_projection_subsystem

theorem sudoku16_xor_weight55_subsystem_panel_restrictions : ∀ a : Nat → Bool, Weight55Projection.Model a → (∃ u ∈ Weight55Panels.patterns, Weight55Panels.Matches a 7 u) ∧ (∃ v ∈ Weight55Panels.patterns, Weight55Panels.Matches a 13 v) := by sorry
