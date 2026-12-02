-- Prove2me | Theorems.hex_c3.hex_eb.Thm_Kyprianou_Ch06_Bridges_subsetInterV2
-- name    : Kyprianou.Ch06.Bridges.subsetInterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:01:43.186492+00:00
-- url     : https://prove2.me/theorems/c3eb7497-29d8-56d4-94a0-486507936d00
-- title:
--   A common subset sits in the intersection
-- statement:
--   A set below two sets is below their intersection. Used to combine restriction bounds in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: intersection bound. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.subsetInterV2 (α : Type) (S T U : Set α) (h1 : S ⊆ T) (h2 : S ⊆ U) : S ⊆ T ∩ U := by sorry
