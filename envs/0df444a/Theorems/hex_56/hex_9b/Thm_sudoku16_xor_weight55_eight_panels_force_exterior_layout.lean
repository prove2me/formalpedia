-- Prove2me | Theorems.hex_56.hex_9b.Thm_sudoku16_xor_weight55_eight_panels_force_exterior_layout
-- name    : sudoku16_xor_weight55_eight_panels_force_exterior_layout
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:34:09.843759+00:00
-- url     : https://prove2.me/theorems/569b8a90-b756-5b96-8c43-c5525332e22f
-- title:
--   Eight panels determine all fourteen exterior panels above each catalogue key
-- statement:
--   Any exterior model matching a catalogue entry on panels 0,1,4,6,7,9,10,13 agrees with the entry on all fourteen exterior panels.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_9e.hex_39.Def_sudoku16_xor_weight55_exterior_panel_keys

theorem sudoku16_xor_weight55_eight_panels_force_exterior_layout : ∀ (a : Nat → Bool) (t : Fin 397), Weight55Exterior.Model a → ExteriorKeys.Matches a t → Weight55Exterior.Agrees a t := by sorry
