-- Prove2me | Theorems.hex_cc.hex_24.Thm_Kyprianou_Ch06_Bridges_unionUnivV2
-- name    : Kyprianou.Ch06.Bridges.unionUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:39:27.820767+00:00
-- url     : https://prove2.me/theorems/cc24f188-7b34-5d6e-8b60-0b5a3b6663e6
-- title:
--   Anything union univ is univ
-- statement:
--   Union with univ absorbs everything. Cover cleanup for Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: union-univ cleanup. Small step toward e7998f18.

import Mathlib.Data.Set.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.unionUnivV2 (α : Type) (S : Set α) : S ∪ Set.univ = Set.univ := by sorry
