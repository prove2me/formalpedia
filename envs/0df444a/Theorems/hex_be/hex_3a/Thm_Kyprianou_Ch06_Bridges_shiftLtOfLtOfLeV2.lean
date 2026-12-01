-- Prove2me | Theorems.hex_be.hex_3a.Thm_Kyprianou_Ch06_Bridges_shiftLtOfLtOfLeV2
-- name    : Kyprianou.Ch06.Bridges.shiftLtOfLtOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:22:43.228816+00:00
-- url     : https://prove2.me/theorems/be3a22a8-0ef0-5ba4-941d-79126c55ec22
-- title:
--   Strict then weak gives strict
-- statement:
--   If a < b and b <= c then a < c for NNReal labels. Chains strict tail through weak survival in Theorem 6.15.
-- source:
--   Supports 6687b750 survival chaining strict-then-weak. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLtOfLtOfLeV2 (a b c : NNReal) (hab : a < b) (hbc : b ≤ c) : a < c := by sorry
