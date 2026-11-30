-- Prove2me | Theorems.hex_7f.hex_e8.Thm_Scott1980_Neighborhood_Exercise516_expand_iterate_eq
-- name    : Scott1980.Neighborhood.Exercise516.expand_iterate_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:19:00.524134+00:00
-- url     : https://prove2.me/theorems/7fe8434b-ecef-5062-b1f0-e9d9aaf3c3dc
-- title:
--   Exercise516: expand iterate eq
-- statement:
--   **The bridge.** The `k`-fold morphism iterate of `[0]` is the Thue–Morse parity prefix of length
--   `2ᵏ`: `expandᵏ[0] = tmList (2ᵏ)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L200-L204
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L200-L204

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.expand_iterate_eq (k : ℕ) : (expand^[k] [false] : Str) = tmList (2 ^ k) := by sorry
