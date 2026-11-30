-- Prove2me | Theorems.hex_a4.hex_df.Thm_Sendov_l1_le_l1row
-- name    : Sendov.l1_le_l1row
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:05:18.244351+00:00
-- url     : https://prove2.me/theorems/a4df97f3-6c1c-524b-8bc2-5d9c31bde7eb
-- title:
--   Sendov: l1 le l1row
-- statement:
--   `l1` of an entry is at most `l1row` of the row.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/PackBridge.lean#L497-L505
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/PackBridge.lean#L497-L505

import Definitions.hex_da.hex_c3.Def_Sendov_FiniteRange_Pack
import Definitions.hex_e9.hex_ce.Def_Sendov_FiniteRange_Recurrence
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
set_option autoImplicit false
open Sendov

theorem Sendov.l1_le_l1row : ∀ (r : List (List ℤ)) (p : List ℤ), p ∈ r → l1 p ≤ l1row r := by sorry
