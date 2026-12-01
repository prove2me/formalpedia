-- Prove2me | Theorems.hex_55.hex_41.Thm_Kyprianou_Ch06_Bridges_shiftSubSelfV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:07:14.687434+00:00
-- url     : https://prove2.me/theorems/5541c213-03a7-5abc-b020-ecec01501200
-- title:
--   Shift difference with itself is zero
-- statement:
--   An NNReal label minus itself is zero. Base case for shift injectivity on surviving tails in Theorem 6.15.
-- source:
--   Supports strict-tail regeneration e7998f18: diagonal case for tail shift map. Needed for Theorem 6.15 plan 0398e7da bounded-window transfer.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftSubSelfV2 (a : NNReal) : a - a = 0 := by sorry
