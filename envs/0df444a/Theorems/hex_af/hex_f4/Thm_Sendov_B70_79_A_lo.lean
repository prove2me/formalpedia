-- Prove2me | Theorems.hex_af.hex_f4.Thm_Sendov_B70_79_A_lo
-- name    : Sendov.B70_79.A_lo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:50:51.804302+00:00
-- url     : https://prove2.me/theorems/aff4aad1-e686-4cbc-9cf1-813cd0d58420
-- title:
--   B70 79: A lo
-- statement:
--   The B70 79 construction uses the A lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree70_79.lean#L34-L34
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree70_79.lean#L34-L34

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_ba.hex_a6.Def_Sendov_FiniteRange_Degree70_79
set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B70_79

theorem Sendov.B70_79.A_lo (α : ℝ) : A 70 α = 1 - 2 * α / 69 := by sorry
