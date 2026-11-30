-- Prove2me | Theorems.hex_b7.hex_ed.Thm_Sendov_B20_22_finite_range
-- name    : Sendov.B20_22.finite_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:27:09.799513+00:00
-- url     : https://prove2.me/theorems/b7ed5567-68ca-50be-8e27-537eccc89b63
-- title:
--   B20 22: finite range
-- statement:
--   **The batch `20 ≤ n ≤ 22`.**
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree20_22.lean#L142-L169
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree20_22.lean#L142-L169

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_04.hex_f6.Def_Sendov_FiniteRange_Degree20_22
set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B20_22
set_option maxHeartbeats 2000000

theorem Sendov.B20_22.finite_range {n : ℕ} (h0 : 20 ≤ n) (h1 : n ≤ 22) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 := by sorry
