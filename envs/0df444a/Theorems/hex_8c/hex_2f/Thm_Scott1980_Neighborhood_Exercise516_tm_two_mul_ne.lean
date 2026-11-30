-- Prove2me | Theorems.hex_8c.hex_2f.Thm_Scott1980_Neighborhood_Exercise516_tm_two_mul_ne
-- name    : Scott1980.Neighborhood.Exercise516.tm_two_mul_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:21:13.274133+00:00
-- url     : https://prove2.me/theorems/8c2f6aa1-5f17-5c4e-830a-5c8bc3fd12ca
-- title:
--   Exercise516: tm two mul ne
-- statement:
--   An even-indexed symbol differs from its successor: `tm (2x) ≠ tm (2x+1)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L37-L39
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L37-L39

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise516.tm_two_mul_ne (x : ℕ) : tm (2 * x) ≠ tm (2 * x + 1) := by sorry
