-- Prove2me | Theorems.hex_bf.hex_fc.Thm_Kyprianou_Ch06_Bridges_complComplV2
-- name    : Kyprianou.Ch06.Bridges.complComplV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:57:35.439691+00:00
-- url     : https://prove2.me/theorems/bffcf57a-0ca5-53ec-af3f-a6dbf5ea83fa
-- title:
--   Double complement cancels
-- statement:
--   Double complement is identity. Involution for prior/tail complements in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: complement involution. Small step toward e7998f18.

import Mathlib.Data.Set.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.complComplV2 (α : Type) (S : Set α) : Set.compl (Set.compl S) = S := by sorry
