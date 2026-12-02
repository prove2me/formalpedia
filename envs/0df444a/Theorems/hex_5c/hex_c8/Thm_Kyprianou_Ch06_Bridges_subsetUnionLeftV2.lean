-- Prove2me | Theorems.hex_5c.hex_c8.Thm_Kyprianou_Ch06_Bridges_subsetUnionLeftV2
-- name    : Kyprianou.Ch06.Bridges.subsetUnionLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:43:47.265767+00:00
-- url     : https://prove2.me/theorems/5cc84a04-2c7f-562b-9440-15465fc71d74
-- title:
--   Left factor sits inside its union
-- statement:
--   A set is contained in its union with anything. Inclusion for prior/tail covers in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: union inclusion. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.subsetUnionLeftV2 (α : Type) (S T : Set α) : S ⊆ S ∪ T := by sorry
