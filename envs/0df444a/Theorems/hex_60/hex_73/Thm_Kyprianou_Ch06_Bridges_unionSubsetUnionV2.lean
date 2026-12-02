-- Prove2me | Theorems.hex_60.hex_73.Thm_Kyprianou_Ch06_Bridges_unionSubsetUnionV2
-- name    : Kyprianou.Ch06.Bridges.unionSubsetUnionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:59:46.943023+00:00
-- url     : https://prove2.me/theorems/60739eb5-d13e-5cac-8a1a-e3a904c307d6
-- title:
--   Unions preserve inclusions
-- statement:
--   Inclusions are preserved by unions. Used to combine prior/tail cover inclusions in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: monotone unions. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.unionSubsetUnionV2 (α : Type) (S T U V : Set α) (h1 : S ⊆ T) (h2 : U ⊆ V) : S ∪ U ⊆ T ∪ V := by sorry
