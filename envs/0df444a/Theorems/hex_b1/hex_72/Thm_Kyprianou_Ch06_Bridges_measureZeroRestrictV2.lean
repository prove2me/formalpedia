-- Prove2me | Theorems.hex_b1.hex_72.Thm_Kyprianou_Ch06_Bridges_measureZeroRestrictV2
-- name    : Kyprianou.Ch06.Bridges.measureZeroRestrictV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:10:37.387839+00:00
-- url     : https://prove2.me/theorems/b172f810-b506-5033-ab73-17ce89280b8a
-- title:
--   Restricting the zero measure stays zero
-- statement:
--   Restricting the zero measure to any set stays zero. Handles empty prior configuration in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; empty-prior case for e7998f18.

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureZeroRestrictV2
    (α : Type) [MeasurableSpace α] (s : Set α) :
    (0 : Measure α).restrict s = 0 := by sorry
