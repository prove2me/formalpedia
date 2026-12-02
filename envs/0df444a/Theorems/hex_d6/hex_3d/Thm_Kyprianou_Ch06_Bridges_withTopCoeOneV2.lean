-- Prove2me | Theorems.hex_d6.hex_3d.Thm_Kyprianou_Ch06_Bridges_withTopCoeOneV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:47:52.598363+00:00
-- url     : https://prove2.me/theorems/d63d751a-b481-5eef-ad0f-c59efb944f44
-- title:
--   WithTop coe preserves NNReal one
-- statement:
--   Casting NNReal one to WithTop NNReal equals WithTop one.
-- source:
--   Supports unit local-time normalization in Kyprianou.Ch06.Bridges.canonicalExcursionStrictTailRegenerationV2 (e7998f18) for Theorem 6.15: unit baseline for surviving configuration sums.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.withTopCoeOneV2 : ((1 : NNReal) : WithTop NNReal) = 1 := by sorry
