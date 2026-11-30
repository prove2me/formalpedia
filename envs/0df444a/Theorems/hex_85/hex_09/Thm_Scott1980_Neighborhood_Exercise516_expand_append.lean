-- Prove2me | Theorems.hex_85.hex_09.Thm_Scott1980_Neighborhood_Exercise516_expand_append
-- name    : Scott1980.Neighborhood.Exercise516.expand_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:08:43.553145+00:00
-- url     : https://prove2.me/theorems/85090a45-272e-5d1d-be70-0ad62fabc87a
-- title:
--   Exercise516: expand append
-- statement:
--   `expand` distributes over append (it is a monoid morphism `Σ* → Σ*`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L60-L63
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L60-L63

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.expand_append (σ τ : Str) : expand (σ ++ τ) = expand σ ++ expand τ := by sorry
