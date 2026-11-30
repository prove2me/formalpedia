-- Prove2me | Theorems.hex_d7.hex_43.Thm_Scott1980_Neighborhood_Exercise516_strBot_mem_cone
-- name    : Scott1980.Neighborhood.Exercise516.strBot_mem_cone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:20:00.730347+00:00
-- url     : https://prove2.me/theorems/d74312e6-90c6-50ed-9b82-d1ab2e8b05c5
-- title:
--   Exercise516: str Bot mem cone
-- statement:
--   `(strBot τ)` has the cone of `σ` as a neighbourhood iff `σ` is a prefix of `τ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L224-L226
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L224-L226

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.strBot_mem_cone {σ τ : Str} : (strBot τ).mem (cone σ) ↔ σ <+: τ := by sorry
