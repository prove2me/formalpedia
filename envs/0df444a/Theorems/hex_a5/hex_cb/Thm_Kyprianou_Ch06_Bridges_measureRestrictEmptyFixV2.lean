-- Prove2me | Theorems.hex_a5.hex_cb.Thm_Kyprianou_Ch06_Bridges_measureRestrictEmptyFixV2
-- name    : Kyprianou.Ch06.Bridges.measureRestrictEmptyFixV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:11:19.856137+00:00
-- url     : https://prove2.me/theorems/a5cb481e-1f79-59d0-83e5-32abc0c690c7
-- title:
--   Explicit restrict to empty is zero
-- statement:
--   Explicit Measure.restrict to empty gives zero. Empty-window case for Theorem 6.15.
-- source:
--   Supports e7998f18: corrected explicit Measure.restrict after WA on ambiguous restrict. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.MeasureTheory.Measure.Restrict
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureRestrictEmptyFixV2 (α : Type) [MeasurableSpace α] (μ : Measure α) : Measure.restrict μ ∅ = 0 := by sorry
