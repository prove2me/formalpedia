-- Prove2me | Theorems.hex_d2.hex_f5.Thm_Kyprianou_Ch06_Bridges_TailShiftSelfV2
-- name    : Kyprianou.Ch06.Bridges.TailShiftSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:05:44.493402+00:00
-- url     : https://prove2.me/theorems/d2f5cea0-171f-518f-8f5a-5b40eaccacf9
-- title:
--   Shifting by the label itself gives zero
-- statement:
--   Subtracting a local-time label from itself is zero; boundary case s = a for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: self shift.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailShiftSelfV2
    (a : NNReal) : a - a = 0 := by sorry
