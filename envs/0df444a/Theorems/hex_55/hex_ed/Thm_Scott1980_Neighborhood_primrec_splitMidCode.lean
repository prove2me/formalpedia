-- Prove2me | Theorems.hex_55.hex_ed.Thm_Scott1980_Neighborhood_primrec_splitMidCode
-- name    : Scott1980.Neighborhood.primrec_splitMidCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:58:12.541882+00:00
-- url     : https://prove2.me/theorems/55edeaf2-6c5b-509f-b2aa-1fa47854d838
-- title:
--   Neighborhood: primrec split Mid Code
-- statement:
--   The Neighborhood construction uses the primrec split Mid Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L203-L205
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L203-L205

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.primrec_splitMidCode : Nat.Primrec splitMidCode := by sorry
