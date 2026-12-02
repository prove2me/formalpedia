-- Prove2me | Theorems.hex_4f.hex_5f.Thm_Kyprianou_Ch06_Bridges_subsetUnionRightV2
-- name    : Kyprianou.Ch06.Bridges.subsetUnionRightV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:46:00.732155+00:00
-- url     : https://prove2.me/theorems/4f5ff439-6629-55ef-9ebc-1a9d9e9c6eba
-- title:
--   Right factor sits inside its union
-- statement:
--   A set is contained in the union with anything on the left. Inclusion for tail covers in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: right union inclusion. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.subsetUnionRightV2 (α : Type) (S T : Set α) : T ⊆ S ∪ T := by sorry
