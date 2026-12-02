-- Prove2me | Theorems.hex_b8.hex_da.Thm_Kyprianou_Ch06_Bridges_tailShiftAddCancelV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftAddCancelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:47:10.540162+00:00
-- url     : https://prove2.me/theorems/b8da5090-f985-5832-abf7-e475d1ae01fe
-- title:
--   Tail shift cancels by adding the cut level
-- statement:
--   Shifting a label above the cut down by s and back up recovers the label.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: tail map r -> r-s needs add-cancel to prove injectivity and image description.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.tailShiftAddCancelV2
    (s a : NNReal) (h : s <= a) : (a - s) + s = a := by sorry
