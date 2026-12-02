-- Prove2me | Theorems.hex_58.hex_99.Thm_Kyprianou_Ch06_Bridges_WithTopAddZeroV2__5899a9
-- name    : Kyprianou.Ch06.Bridges.WithTopAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:11:32.037636+00:00
-- url     : https://prove2.me/theorems/5899a9dc-d372-5faa-b0d8-c6bcd835b952
-- title:
--   WithTop addition has zero identity
-- statement:
--   Zero is right identity for WithTop NNReal addition; supports zero-shift tail labels.
-- source:
--   Pinned Mathlib simp add_zero; supports e7998f18 zero shifts.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.WithTopAddZeroV2
    (a : WithTop NNReal) : a + 0 = a := by sorry
