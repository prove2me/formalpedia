-- Prove2me | Theorems.hex_ce.hex_d5.Thm_Sendov_B16_18_A_hi
-- name    : Sendov.B16_18.A_hi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:07:27.257989+00:00
-- url     : https://prove2.me/theorems/ced5e3d3-93e8-57ec-8a3e-d6045005ef94
-- title:
--   B16 18: A hi
-- statement:
--   The B16 18 construction uses the A hi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree16_18.lean#L36-L36
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree16_18.lean#L36-L36

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_08.hex_35.Def_Sendov_FiniteRange_Degree16_18
set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B16_18

theorem Sendov.B16_18.A_hi (α : ℝ) : A 18 α = 1 - 2 * α / 17 := by sorry
