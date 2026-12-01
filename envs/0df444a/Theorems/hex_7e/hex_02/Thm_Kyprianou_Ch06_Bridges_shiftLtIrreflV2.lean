-- Prove2me | Theorems.hex_7e.hex_02.Thm_Kyprianou_Ch06_Bridges_shiftLtIrreflV2
-- name    : Kyprianou.Ch06.Bridges.shiftLtIrreflV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:18:19.947063+00:00
-- url     : https://prove2.me/theorems/7e02ab44-1bb9-517f-892b-dbc5a3bb97d2
-- title:
--   Strict label order is irreflexive
-- statement:
--   No NNReal label is strictly below itself. Gives disjointness of prior {r <= s} and tail {r > s} cut in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: strict cut r>s vs r<=s disjoint at boundary. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLtIrreflV2 (s : NNReal) : ¬ s < s := by sorry
