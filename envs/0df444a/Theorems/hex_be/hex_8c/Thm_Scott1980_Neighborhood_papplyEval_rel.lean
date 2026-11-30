-- Prove2me | Theorems.hex_be.hex_8c.Thm_Scott1980_Neighborhood_papplyEval_rel
-- name    : Scott1980.Neighborhood.papplyEval_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:56.874209+00:00
-- url     : https://prove2.me/theorems/be8cc849-1438-5ff0-9ba9-62091edf6349
-- title:
--   Neighborhood: papply Eval rel
-- statement:
--   The Neighborhood construction uses the papply Eval rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise721.lean#L137-L140
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise721.lean#L137-L140

import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_fa.hex_c2.Def_Scott1980_Neighborhood_Exercise721
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β : Type*}

theorem Scott1980.Neighborhood.papplyEval_rel {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}
    {Φ : Set (Set (ApproximableMap V W))} {A : Set (Set α)} {B : Set (Set β)} :
    (papplyEval V W).rel Φ A B ↔ (funSpace V W).PDmem Φ ∧ V.PDmem A ∧ W.PDmem B ∧
      ∀ G ∈ Φ, ∀ X ∈ A, ∃ Y ∈ B, (eval V W).rel G X Y := by sorry
