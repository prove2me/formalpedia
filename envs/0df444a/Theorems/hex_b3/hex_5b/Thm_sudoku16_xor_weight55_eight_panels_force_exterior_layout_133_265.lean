-- Prove2me | Theorems.hex_b3.hex_5b.Thm_sudoku16_xor_weight55_eight_panels_force_exterior_layout_133_265
-- name    : sudoku16_xor_weight55_eight_panels_force_exterior_layout_133_265
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:29:50.801646+00:00
-- url     : https://prove2.me/theorems/b35b9245-be94-5ccf-81e6-240ac09ea5ea
-- title:
--   Eight-panel reconstruction for exterior entries 133 through 264
-- statement:
--   For every listed index from 133 through 264, agreement with its eight-panel signature forces full exterior agreement in any model of the exterior clauses.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_9e.hex_39.Def_sudoku16_xor_weight55_exterior_panel_keys

theorem sudoku16_xor_weight55_eight_panels_force_exterior_layout_133_265 : ∀ (t : Fin 397), 133 ≤ t.val → t.val < 265 → ∀ a : Nat → Bool, Weight55Exterior.Model a → ExteriorKeys.Matches a t → Weight55Exterior.Agrees a t := by sorry
