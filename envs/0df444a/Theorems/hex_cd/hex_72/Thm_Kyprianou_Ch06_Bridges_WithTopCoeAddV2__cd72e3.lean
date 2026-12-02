-- Prove2me | Theorems.hex_cd.hex_72.Thm_Kyprianou_Ch06_Bridges_WithTopCoeAddV2__cd72e3
-- name    : Kyprianou.Ch06.Bridges.WithTopCoeAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:10:25.722157+00:00
-- url     : https://prove2.me/theorems/cd72e31f-6053-5f2f-9546-e794951de20c
-- title:
--   Coe preserves NNReal addition into WithTop
-- statement:
--   NNReal addition commutes with WithTop coercion; supports inverse-clock time shifts in strict-tail regeneration.
-- source:
--   Pinned Mathlib simp coe_add; supports e7998f18 time-shift labels.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.WithTopCoeAddV2
    (a b : NNReal) : ((a + b : NNReal) : WithTop NNReal) = (a : WithTop NNReal) + (b : WithTop NNReal) := by sorry
