-- Prove2me | Theorems.hex_66.hex_b8.Thm_Scott1980_Neighborhood_Exercise516_tmList_le_tElt
-- name    : Scott1980.Neighborhood.Exercise516.tmList_le_tElt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:21:21.264586+00:00
-- url     : https://prove2.me/theorems/66b807e0-fed0-54dd-83de-b791fa369359
-- title:
--   Exercise516: tm List le t Elt
-- statement:
--   **Property (a), prefix form.** Every Thue–Morse parity prefix is a prefix of `t`:
--   `(tmList n)⊥ ⊑ t` for all `n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L245-L251
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L245-L251

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.tmList_le_tElt (n : ℕ) : strBot (tmList n) ≤ tElt := by sorry
