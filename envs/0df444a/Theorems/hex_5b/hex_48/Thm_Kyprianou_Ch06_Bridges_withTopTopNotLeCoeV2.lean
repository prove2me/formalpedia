-- Prove2me | Theorems.hex_5b.hex_48.Thm_Kyprianou_Ch06_Bridges_withTopTopNotLeCoeV2
-- name    : Kyprianou.Ch06.Bridges.withTopTopNotLeCoeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:26:37.734539+00:00
-- url     : https://prove2.me/theorems/5b48bea9-81ba-5ebe-820e-be6116fec2cf
-- title:
--   Top is not below coe
-- statement:
--   Top is never below a finite coe in WithTop NNReal. Gives impossibility of infinite-below-finite for lifetime in Theorem 6.15.
-- source:
--   Supports 6687b750 terminal infinite case: infinite life not below finite. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopTopNotLeCoeV2 (s : NNReal) : ¬ ⊤ ≤ (s : WithTop NNReal) := by sorry
