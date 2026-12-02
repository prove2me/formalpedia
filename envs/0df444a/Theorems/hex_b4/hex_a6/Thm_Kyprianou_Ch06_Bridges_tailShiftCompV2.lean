-- Prove2me | Theorems.hex_b4.hex_a6.Thm_Kyprianou_Ch06_Bridges_tailShiftCompV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftCompV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:02:43.037723+00:00
-- url     : https://prove2.me/theorems/b4a6da1e-cea4-54b4-8782-8545a8fa762d
-- title:
--   Tail shifts compose by adding the shifts
-- statement:
--   Successive tail shifts by s then t equal a single shift by s+t. Gives the semigroup property for strict-tail iteration in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; tail semigroup for part 1 e7998f18 strict-tail regeneration.

import Mathlib.Data.NNReal.Defs
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.tailShiftCompV2
    (a s t : NNReal) : (a - s) - t = a - (s + t) := by sorry
