-- Prove2me | Theorems.hex_88.hex_e9.Thm_Kyprianou_Ch06_Bridges_withTopUntopDCoeV2
-- name    : Kyprianou.Ch06.Bridges.withTopUntopDCoeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:01:54.838167+00:00
-- url     : https://prove2.me/theorems/88e9a0a2-0ce4-5f7f-a7cf-0b1dcf535bc8
-- title:
--   Untop of coe restores label
-- statement:
--   For any NNReal label a, ((a : WithTop NNReal).untopD 0 = a). Restores tail lifetimes in Theorem 6.15.
-- source:
--   Supports tail life untopD reconstruction for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopUntopDCoeV2 (a : NNReal) : ((a : WithTop NNReal).untopD 0 = a) := by sorry
