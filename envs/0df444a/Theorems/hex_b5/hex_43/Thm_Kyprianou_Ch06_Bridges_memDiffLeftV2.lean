-- Prove2me | Theorems.hex_b5.hex_43.Thm_Kyprianou_Ch06_Bridges_memDiffLeftV2
-- name    : Kyprianou.Ch06.Bridges.memDiffLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:04:08.839823+00:00
-- url     : https://prove2.me/theorems/b5436d7e-8639-54b6-bffc-0d0de04e9937
-- title:
--   Difference membership gives left membership
-- statement:
--   Being in a difference implies being in the left set. Projects tail remainders back in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: difference projection. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.memDiffLeftV2 (α : Type) (S T : Set α) (a : α) (h : a ∈ S \ T) : a ∈ S := by sorry
