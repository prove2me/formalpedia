-- Prove2me | Theorems.hex_ad.hex_2e.Thm_Sendov_B44_45_finite_range
-- name    : Sendov.B44_45.finite_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:38:27.622617+00:00
-- url     : https://prove2.me/theorems/ad2edbca-bff6-49ee-96b5-15751cfded0f
-- title:
--   B44 45: finite range
-- statement:
--   **The batch `44 ≤ n ≤ 45`.**
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree44_45.lean#L190-L217
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree44_45.lean#L190-L217

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_35.hex_67.Def_Sendov_FiniteRange_Degree44_45
set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B44_45
set_option maxHeartbeats 2000000

theorem Sendov.B44_45.finite_range {n : ℕ} (h0 : 44 ≤ n) (h1 : n ≤ 45) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 := by sorry
