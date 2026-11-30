-- Prove2me | Theorems.hex_59.hex_70.Thm_Scott1980_Neighborhood_Exercise722_autStateCard_le_card
-- name    : Scott1980.Neighborhood.Exercise722.autStateCard_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:28.998132+00:00
-- url     : https://prove2.me/theorems/59709642-a907-5b0a-ba6d-7220a5571710
-- title:
--   Exercise722: aut State Card le card
-- statement:
--   The Exercise722 construction uses the aut State Card le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L154-L177
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L154-L177

import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
import Definitions.hex_ab.hex_c8.Def_Scott1980_Neighborhood_Exercise722Words
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}

theorem Scott1980.Neighborhood.Exercise722.autStateCard_le_card (e : SExpr) : autStateCard e ≤ Fintype.card (autState e) := by sorry
