-- Prove2me | Theorems.hex_bc.hex_ec.Thm_Scott1980_Neighborhood_Exercise722_primrec_ssysInterEqChar
-- name    : Scott1980.Neighborhood.Exercise722.primrec_ssysInterEqChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:44.070452+00:00
-- url     : https://prove2.me/theorems/bcecc069-cf15-5bc8-88ca-65dd99196eb8
-- title:
--   Exercise722: primrec ssys Inter Eq Char
-- statement:
--   The Exercise722 construction uses the primrec ssys Inter Eq Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L899-L937
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L899-L937

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000

theorem Scott1980.Neighborhood.Exercise722.primrec_ssysInterEqChar : Nat.Primrec ssysInterEqChar := by sorry
