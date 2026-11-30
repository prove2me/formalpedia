-- Prove2me | Theorems.hex_4e.hex_61.Thm_Scott1980_Neighborhood_Exercise516_tm_two_mul_add_one
-- name    : Scott1980.Neighborhood.Exercise516.tm_two_mul_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:35:09.056261+00:00
-- url     : https://prove2.me/theorems/4e613ae5-38bd-5547-bce9-220a0285d9a6
-- title:
--   Exercise516: tm two mul add one
-- statement:
--   The odd recurrence `tm (2n+1) = ¬ tm n` (appending a `1`-digit flips the parity).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L162-L163
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L162-L163

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.tm_two_mul_add_one (n : ℕ) : tm (2 * n + 1) = !tm n := by sorry
