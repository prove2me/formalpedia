-- Prove2me | Theorems.hex_4e.hex_d5.Thm_Scott1980_Neighborhood_Exercise722_inS_eq_range_denote
-- name    : Scott1980.Neighborhood.Exercise722.inS_eq_range_denote
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:27.396817+00:00
-- url     : https://prove2.me/theorems/4ed556c0-9438-507b-92e5-5f585d09a66e
-- title:
--   Exercise722: in S eq range denote
-- statement:
--   The Exercise722 construction uses the in S eq range denote property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L188-L196
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L188-L196

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722

theorem Scott1980.Neighborhood.Exercise722.inS_eq_range_denote : {X | InS X} = denote '' {e | (denote e).Nonempty} := by sorry
