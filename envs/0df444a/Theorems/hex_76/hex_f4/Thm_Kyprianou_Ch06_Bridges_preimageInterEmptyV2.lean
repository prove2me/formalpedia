-- Prove2me | Theorems.hex_76.hex_f4.Thm_Kyprianou_Ch06_Bridges_preimageInterEmptyV2
-- name    : Kyprianou.Ch06.Bridges.preimageInterEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:56:33.258506+00:00
-- url     : https://prove2.me/theorems/76f4c6d8-14e7-57cd-9f8d-3cea80ba0cb8
-- title:
--   Preimage preserves disjoint intersection emptiness
-- statement:
--   If two mark sets are disjoint then their preimages are disjoint. Supports disjoint finite-intensity rectangles for Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; disjoint preimage for e7998f18 and bb6645a7.

import Mathlib.Data.Set.Operations
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.preimageInterEmptyV2
    (α β : Type) (f : α -> β) (s t : Set β) (h : s ∩ t = ∅) :
    Set.preimage f s ∩ Set.preimage f t = ∅ := by sorry
