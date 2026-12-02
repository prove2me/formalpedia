-- Prove2me | Theorems.hex_c3.hex_63.Thm_Kyprianou_Ch06_Bridges_memDiffRightV2
-- name    : Kyprianou.Ch06.Bridges.memDiffRightV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:04:09.068466+00:00
-- url     : https://prove2.me/theorems/c3637ba9-e7ce-5048-9364-ce63454c4639
-- title:
--   Difference membership avoids the right set
-- statement:
--   Being in a difference implies avoiding the removed set. Separates tail remainders in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: difference separation. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.memDiffRightV2 (α : Type) (S T : Set α) (a : α) (h : a ∈ S \ T) : a ∉ T := by sorry
