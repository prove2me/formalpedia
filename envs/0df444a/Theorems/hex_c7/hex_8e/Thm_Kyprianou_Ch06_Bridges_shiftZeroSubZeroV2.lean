-- Prove2me | Theorems.hex_c7.hex_8e.Thm_Kyprianou_Ch06_Bridges_shiftZeroSubZeroV2
-- name    : Kyprianou.Ch06.Bridges.shiftZeroSubZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:28:44.137882+00:00
-- url     : https://prove2.me/theorems/c78e7fd1-a1cd-59f1-8175-43a3384d6927
-- title:
--   Zero minus anything is zero
-- statement:
--   0 - a = 0 for NNReal labels. Empty-prefix tail base in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: s=0 tail shift base. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftZeroSubZeroV2 (a : NNReal) : 0 - a = 0 := by sorry
