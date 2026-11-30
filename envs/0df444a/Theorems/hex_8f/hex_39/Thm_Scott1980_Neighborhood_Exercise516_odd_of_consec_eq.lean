-- Prove2me | Theorems.hex_8f.hex_39.Thm_Scott1980_Neighborhood_Exercise516_odd_of_consec_eq
-- name    : Scott1980.Neighborhood.Exercise516.odd_of_consec_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:21:30.33671+00:00
-- url     : https://prove2.me/theorems/8f3910ef-ed86-59a7-acc3-9d094110a975
-- title:
--   Exercise516: odd of consec eq
-- statement:
--   `tm x = tm (x+1)` forces `x` to be **odd**: equal consecutive symbols only straddle a block
--   boundary `(2m+1, 2m+2)`, never a block `(2m, 2m+1)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L43-L46
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L43-L46

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise516.odd_of_consec_eq {x : ℕ} (h : tm x = tm (x + 1)) : Odd x := by sorry
