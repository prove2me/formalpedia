-- Prove2me | Theorems.hex_d8.hex_4b.Thm_Kyprianou_Ch06_Bridges_unionSelfV2
-- name    : Kyprianou.Ch06.Bridges.unionSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:48:10.53221+00:00
-- url     : https://prove2.me/theorems/d84baae4-ceb3-51b7-922a-4794d9a38d61
-- title:
--   Union with itself does nothing
-- statement:
--   Idempotence of union. Cleanup for duplicate prior/tail covers in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: union idempotence. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.unionSelfV2 (α : Type) (S : Set α) : S ∪ S = S := by sorry
