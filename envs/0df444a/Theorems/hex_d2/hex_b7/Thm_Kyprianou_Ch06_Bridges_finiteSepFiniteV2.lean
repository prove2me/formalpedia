-- Prove2me | Theorems.hex_d2.hex_b7.Thm_Kyprianou_Ch06_Bridges_finiteSepFiniteV2
-- name    : Kyprianou.Ch06.Bridges.finiteSepFiniteV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:45:24.290456+00:00
-- url     : https://prove2.me/theorems/d2b73aa7-389c-5d4a-a8a5-9fd06fbff140
-- title:
--   Separated subset of finite set is finite
-- statement:
--   If s is finite then {x in s | p x} is finite. Gives finite long-mark windows in Theorem 6.15.
-- source:
--   Supports finite long-mark counts for bb6645a7 bounded windows. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.finiteSepFiniteV2 {α : Type} (s : Set α) (p : α → Prop) (h : s.Finite) : {x ∈ s | p x}.Finite := by sorry
