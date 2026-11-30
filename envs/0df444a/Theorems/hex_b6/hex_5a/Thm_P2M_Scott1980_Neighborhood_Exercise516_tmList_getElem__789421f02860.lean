-- Prove2me | Theorems.hex_b6.hex_5a.Thm_P2M_Scott1980_Neighborhood_Exercise516_tmList_getElem__789421f02860
-- name    : P2M_Scott1980_Neighborhood_Exercise516_tmList_getElem__789421f02860
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:23:39.522676+00:00
-- url     : https://prove2.me/theorems/b65ad9ed-5dbe-5030-ae01-a12a992715e2
-- title:
--   P2 M Scott1980 Neighborhood Exercise516 tm List get Elem  789421f02860: P2 M Scott1980 Neighborhood Exercise516 tm List get Elem  789421f02860
-- statement:
--   The `j`-th bit of the length-`n` Thue–Morse prefix is `tm j`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L183-L185
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L183-L185

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood
open Example44 ExampleB NeighborhoodSystem

theorem P2M_Scott1980_Neighborhood_Exercise516_tmList_getElem__789421f02860 {n j : ℕ} (h : j < n) : (tmList n)[j]? = some (tm j) := by sorry

alias «Scott1980».«Neighborhood».«Exercise516».«tmList_getElem?» := P2M_Scott1980_Neighborhood_Exercise516_tmList_getElem__789421f02860
