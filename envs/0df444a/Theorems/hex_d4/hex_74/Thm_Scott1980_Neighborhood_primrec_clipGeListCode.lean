-- Prove2me | Theorems.hex_d4.hex_74.Thm_Scott1980_Neighborhood_primrec_clipGeListCode
-- name    : Scott1980.Neighborhood.primrec_clipGeListCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:54.102328+00:00
-- url     : https://prove2.me/theorems/d4744591-2364-5831-a1ba-c133aaf988ef
-- title:
--   Neighborhood: primrec clip Ge List Code
-- statement:
--   The Neighborhood construction uses the primrec clip Ge List Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L123-L126
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L123-L126

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.primrec_clipGeListCode : Nat.Primrec (fun t : ℕ => clipGeListCode t.unpair.1 t.unpair.2) := by sorry
