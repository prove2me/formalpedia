-- Prove2me | Theorems.hex_63.hex_91.Thm_P2M_Scott1980_Neighborhood_ApproximableMap_iterElem_zero__97bfb190bd7e
-- name    : P2M_Scott1980_Neighborhood_ApproximableMap_iterElem_zero__97bfb190bd7e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:11:20.070427+00:00
-- url     : https://prove2.me/theorems/6391f896-073d-57b8-a886-c5b060a897dc
-- title:
--   P2 M Scott1980 Neighborhood Approximable Map iter Elem zero  97bfb190bd7e: P2 M Scott1980 Neighborhood Approximable Map iter Elem zero  97bfb190bd7e
-- statement:
--   The P2 M Scott1980 Neighborhood Approximable Map iter Elem zero  97bfb190bd7e construction uses the P2 M Scott1980 Neighborhood Approximable Map iter Elem zero  97bfb190bd7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L90-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L90-L91

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem P2M_Scott1980_Neighborhood_ApproximableMap_iterElem_zero__97bfb190bd7e (f : ApproximableMap V V) : f.iterElem 0 = V.bot := by sorry

alias «Scott1980».«Neighborhood».«ApproximableMap».«iterElem_zero'» := P2M_Scott1980_Neighborhood_ApproximableMap_iterElem_zero__97bfb190bd7e
