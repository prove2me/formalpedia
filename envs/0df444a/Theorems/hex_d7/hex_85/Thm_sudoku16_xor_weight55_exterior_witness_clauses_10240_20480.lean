-- Prove2me | Theorems.hex_d7.hex_85.Thm_sudoku16_xor_weight55_exterior_witness_clauses_10240_20480
-- name    : sudoku16_xor_weight55_exterior_witness_clauses_10240_20480
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:54:04.124353+00:00
-- url     : https://prove2.me/theorems/d7851697-ec27-5348-8eab-c90206120115
-- title:
--   Exterior witnesses satisfy weight-55 clauses 10240 through 20479
-- statement:
--   All 397 witnesses satisfy every clause with index in [10240, 20480) that avoids the heavy panel.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_f3.hex_06.Def_sudoku16_xor_weight55_exterior_witness_columns

theorem sudoku16_xor_weight55_exterior_witness_clauses_10240_20480 : ∀ t : Fin 397, ∀ j, 10240 ≤ j → j < 20480 → (Xor55Public.inputDb j &&& Weight55Exterior.heavy) = 0 → FastRUP.Sat (Weight55Exterior.witness t) (Xor55Public.inputDb j) := by sorry
