-- Prove2me | Theorems.hex_b8.hex_89.Thm_Kyprianou_Ch06_Bridges_survivingTopEmptyV2
-- name    : Kyprianou.Ch06.Bridges.survivingTopEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:09:33.68168+00:00
-- url     : https://prove2.me/theorems/b889632f-264b-51ac-9df5-9b8835d0f8f2
-- title:
--   No survival beyond top
-- statement:
--   No lifetime exceeds top, so the surviving set beyond top is empty. Boundary case for lifetime exhaustion in Theorem 6.15.
-- source:
--   Supports stopped law 6687b750: terminal infinite case boundary. Needed for Theorem 6.15 plan 0398e7da handling of life = top.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.survivingTopEmptyV2 {Omega : Type} (life : Omega → WithTop NNReal) : {w : Omega | (⊤ : WithTop NNReal) < life w} = ∅ := by sorry
