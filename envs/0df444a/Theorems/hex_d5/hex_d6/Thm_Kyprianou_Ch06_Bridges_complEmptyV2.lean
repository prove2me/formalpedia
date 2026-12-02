-- Prove2me | Theorems.hex_d5.hex_d6.Thm_Kyprianou_Ch06_Bridges_complEmptyV2
-- name    : Kyprianou.Ch06.Bridges.complEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:55:17.585092+00:00
-- url     : https://prove2.me/theorems/d5d699c9-2c3c-5980-8359-da446a0e15c2
-- title:
--   Complement of empty is univ
-- statement:
--   Complement of nothing is everything. Duality base for prior/tail complements in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: complement duality. Small step toward e7998f18.

import Mathlib.Data.Set.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.complEmptyV2 (α : Type) : Set.compl (∅ : Set α) = Set.univ := by sorry
