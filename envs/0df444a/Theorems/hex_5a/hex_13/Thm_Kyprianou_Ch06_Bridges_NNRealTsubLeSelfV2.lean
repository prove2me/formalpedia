-- Prove2me | Theorems.hex_5a.hex_13.Thm_Kyprianou_Ch06_Bridges_NNRealTsubLeSelfV2
-- name    : Kyprianou.Ch06.Bridges.NNRealTsubLeSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:55:48.601772+00:00
-- url     : https://prove2.me/theorems/5a13d05e-762c-5957-b06e-56e2272d2d7e
-- title:
--   NNReal truncated subtraction bounded
-- statement:
--   Truncated NNReal subtraction is bounded by the original; supports remaining-life bound in strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; part-1 793778fa for e799: remaining-life bound.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.NNRealTsubLeSelfV2
    (a s : NNReal) : a - s <= a := by sorry
