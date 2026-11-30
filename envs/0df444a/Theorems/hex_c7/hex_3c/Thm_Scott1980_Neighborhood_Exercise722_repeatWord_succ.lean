-- Prove2me | Theorems.hex_c7.hex_3c.Thm_Scott1980_Neighborhood_Exercise722_repeatWord_succ
-- name    : Scott1980.Neighborhood.Exercise722.repeatWord_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:11.792279+00:00
-- url     : https://prove2.me/theorems/c73cf0e8-7079-544d-b77e-8cf6c9cbec88
-- title:
--   Exercise722: repeat Word succ
-- statement:
--   The Exercise722 construction uses the repeat Word succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L434-L435
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L434-L435

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.repeatWord_succ (w : List Bool) (n : ℕ) :
    repeatWord w (n + 1) = w ++ repeatWord w n := by sorry
