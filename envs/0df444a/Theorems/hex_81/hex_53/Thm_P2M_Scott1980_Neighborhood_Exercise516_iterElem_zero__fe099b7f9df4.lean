-- Prove2me | Theorems.hex_81.hex_53.Thm_P2M_Scott1980_Neighborhood_Exercise516_iterElem_zero__fe099b7f9df4
-- name    : P2M_Scott1980_Neighborhood_Exercise516_iterElem_zero__fe099b7f9df4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:13.325435+00:00
-- url     : https://prove2.me/theorems/81530ece-1b98-5751-976a-8f2454c0013b
-- title:
--   P2 M Scott1980 Neighborhood Exercise516 iter Elem zero  fe099b7f9df4: P2 M Scott1980 Neighborhood Exercise516 iter Elem zero  fe099b7f9df4
-- statement:
--   The base of the iterated bottom element: `f⁰(⊥) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L108-L110
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L108-L110

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem P2M_Scott1980_Neighborhood_Exercise516_iterElem_zero__fe099b7f9df4 {α : Type*} {V : NeighborhoodSystem α} (f : ApproximableMap V V) :
    f.iterElem 0 = V.bot := by sorry

alias «Scott1980».«Neighborhood».«Exercise516».«iterElem_zero'» := P2M_Scott1980_Neighborhood_Exercise516_iterElem_zero__fe099b7f9df4
