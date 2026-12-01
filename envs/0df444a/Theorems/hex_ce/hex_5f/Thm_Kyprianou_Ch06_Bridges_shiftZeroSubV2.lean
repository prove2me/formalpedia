-- Prove2me | Theorems.hex_ce.hex_5f.Thm_Kyprianou_Ch06_Bridges_shiftZeroSubV2
-- name    : Kyprianou.Ch06.Bridges.shiftZeroSubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:03:28.225516+00:00
-- url     : https://prove2.me/theorems/ce5f3adb-8593-5bc3-aaa8-146136d4e061
-- title:
--   Shift by zero is identity
-- statement:
--   Subtracting zero from an NNReal label leaves it unchanged. Base case for tail-shift induction in Theorem 6.15.
-- source:
--   Supports strict-tail regeneration e7998f18: base case s=0 for tail shift. Needed for Theorem 6.15 plan 0398e7da exhaustion by bounded sets.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftZeroSubV2 (a : NNReal) : a - 0 = a := by sorry
