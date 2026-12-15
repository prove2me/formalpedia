-- Prove2me | Theorems.hex_5a.hex_a8.Thm_sudoku16_xor_weight55_classification_of_separating_panel_sets
-- name    : sudoku16_xor_weight55_classification_of_separating_panel_sets
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:22:22.998125+00:00
-- url     : https://prove2.me/theorems/5aa8d175-294a-57d5-8693-cd553af143ff
-- title:
--   Exactly which panels distinguish the 397 exterior layouts
-- statement:
--   A set of panels distinguishes the 397 displayed layouts exactly when it contains panels 0, 1, 4, 6, 7, 9, 13 and at least one of 10 and 15. Consequently the minimum is eight, with precisely two minimizing choices.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_9e.hex_39.Def_sudoku16_xor_weight55_exterior_panel_keys

theorem sudoku16_xor_weight55_classification_of_separating_panel_sets : ∀ s : Finset (Fin 16), ExteriorKeys.Separates s ↔ ExteriorKeys.required ⊆ s ∧ (10 ∈ s ∨ 15 ∈ s) := by sorry
