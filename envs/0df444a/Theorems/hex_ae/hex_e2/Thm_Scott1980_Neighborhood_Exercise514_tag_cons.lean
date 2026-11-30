-- Prove2me | Theorems.hex_ae.hex_e2.Thm_Scott1980_Neighborhood_Exercise514_tag_cons
-- name    : Scott1980.Neighborhood.Exercise514.tag_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:47:09.761285+00:00
-- url     : https://prove2.me/theorems/aee224db-bdc8-51c4-aa23-b34b078372dd
-- title:
--   Exercise514: tag cons
-- statement:
--   The Exercise514 construction uses the tag cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L79-L80
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L79-L80

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513

theorem Scott1980.Neighborhood.Exercise514.tag_cons (n : ℕ) (ns : List ℕ) (m : ℕ) :
    tag (n :: ns) m = num (n + 1) (tag ns m) := by sorry

attribute [defeq] Scott1980.Neighborhood.Exercise514.tag_cons
