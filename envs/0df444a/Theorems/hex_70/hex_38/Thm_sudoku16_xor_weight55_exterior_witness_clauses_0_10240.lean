-- Prove2me | Theorems.hex_70.hex_38.Thm_sudoku16_xor_weight55_exterior_witness_clauses_0_10240
-- name    : sudoku16_xor_weight55_exterior_witness_clauses_0_10240
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:54:04.337601+00:00
-- url     : https://prove2.me/theorems/70386840-f58d-5995-9e98-bdf0b841ede4
-- title:
--   Exterior witnesses satisfy weight-55 clauses 0 through 10239
-- statement:
--   All 397 witnesses satisfy every clause with index in [0, 10240) that avoids the heavy panel.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_f3.hex_06.Def_sudoku16_xor_weight55_exterior_witness_columns

theorem sudoku16_xor_weight55_exterior_witness_clauses_0_10240 : ∀ t : Fin 397, ∀ j, 0 ≤ j → j < 10240 → (Xor55Public.inputDb j &&& Weight55Exterior.heavy) = 0 → FastRUP.Sat (Weight55Exterior.witness t) (Xor55Public.inputDb j) := by sorry
