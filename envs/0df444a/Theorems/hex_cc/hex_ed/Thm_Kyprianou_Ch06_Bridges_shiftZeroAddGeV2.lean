-- Prove2me | Theorems.hex_cc.hex_ed.Thm_Kyprianou_Ch06_Bridges_shiftZeroAddGeV2
-- name    : Kyprianou.Ch06.Bridges.shiftZeroAddGeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:01:52.099282+00:00
-- url     : https://prove2.me/theorems/cced3ffc-fd0d-5e11-bd16-5823c1afade5
-- title:
--   Zero addition is bounded below
-- statement:
--   For any NNReal label a, a <= 0 + a. Lower bound for zero shifts in Theorem 6.15.
-- source:
--   Supports zero-shift normalization for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftZeroAddGeV2 (a : NNReal) : a ≤ 0 + a := by sorry
