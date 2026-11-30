-- Prove2me | Theorems.hex_8c.hex_ce.Thm_Scott1980_Neighborhood_Exercise516_cone_univ_iff
-- name    : Scott1980.Neighborhood.Exercise516.cone_univ_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:17:17.628911+00:00
-- url     : https://prove2.me/theorems/8ccec27a-e5d3-5e41-be4c-bed3f016faea
-- title:
--   Exercise516: cone univ iff
-- statement:
--   `σΣ* = Σ*` iff `σ = Λ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L229-L233
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L229-L233

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.cone_univ_iff {σ : Str} : cone σ = Set.univ ↔ σ = [] := by sorry
