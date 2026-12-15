-- Prove2me | Theorems.hex_93.hex_75.Thm_sudoku16_xor_weight55_residual_binary_join
-- name    : sudoku16_xor_weight55_residual_binary_join
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:15:54.64133+00:00
-- url     : https://prove2.me/theorems/93756f75-c81d-54df-9082-fd44f152d35d
-- title:
--   The residual catalogue is the exact join of 34 panel pairs
-- statement:
--   An arbitrary profile of fourteen panel words occurs in the 349-entry exterior catalogue if and only if its restrictions to the 34 displayed pairs occur there.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_88.hex_63.Def_sudoku16_xor_weight55_residual_panel_pairs

theorem sudoku16_xor_weight55_residual_binary_join : ∀ x : ExteriorPairJoin.Profile, (∀ e, ExteriorPairJoin.PairOK x e) ↔ ExteriorPairJoin.Occurs x := by sorry
