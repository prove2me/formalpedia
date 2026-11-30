-- Prove2me | Theorems.hex_61.hex_75.Thm_Sendov_B8_9_A_hi
-- name    : Sendov.B8_9.A_hi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:06:12.981701+00:00
-- url     : https://prove2.me/theorems/6175f7ca-a124-43d7-b52e-a6127abfb76f
-- title:
--   B8 9: A hi
-- statement:
--   The B8 9 construction uses the A hi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree8_9.lean#L36-L36
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree8_9.lean#L36-L36

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_95.hex_57.Def_Sendov_FiniteRange_Degree8_9
set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B8_9

theorem Sendov.B8_9.A_hi (α : ℝ) : A 9 α = 1 - 2 * α / 8 := by sorry
