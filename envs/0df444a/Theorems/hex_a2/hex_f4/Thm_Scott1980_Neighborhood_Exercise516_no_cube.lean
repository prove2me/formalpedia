-- Prove2me | Theorems.hex_a2.hex_f4.Thm_Scott1980_Neighborhood_Exercise516_no_cube
-- name    : Scott1980.Neighborhood.Exercise516.no_cube
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:23:31.51442+00:00
-- url     : https://prove2.me/theorems/a2f444ee-55c1-5772-96a0-50c3279defda
-- title:
--   Exercise516: no cube
-- statement:
--   **The Thue–Morse sequence is cube-free.** A cube of period `p ≥ 1` (the factor `a·a·a` with
--   `|a| = p`) is in particular an overlap, so none exists.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L175-L178
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L175-L178

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise516.no_cube (i p : ℕ) (hp : 1 ≤ p) :
    ¬ ∀ k, k < 2 * p → tm (i + k) = tm (i + p + k) := by sorry
