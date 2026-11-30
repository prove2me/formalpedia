-- Prove2me | Theorems.hex_75.hex_0a.Thm_Scott1980_Neighborhood_Exercise516_tmOp_strBot_expand
-- name    : Scott1980.Neighborhood.Exercise516.tmOp_strBot_expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:12:30.928872+00:00
-- url     : https://prove2.me/theorems/750acaab-b8af-4c2a-960b-7b703042b718
-- title:
--   Exercise516: tm Op str Bot expand
-- statement:
--   **The Thue–Morse trajectory.** On a partial element whose string starts with `0`, `Φ` acts as the
--   Thue–Morse morphism `expand`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L99-L103
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L99-L103

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.tmOp_strBot_expand (ρ : Str) :
    tmOp.toElementMap (strBot (false :: ρ)) = strBot (expand (false :: ρ)) := by sorry
