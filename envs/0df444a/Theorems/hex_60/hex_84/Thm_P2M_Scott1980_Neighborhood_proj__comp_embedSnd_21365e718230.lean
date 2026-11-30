-- Prove2me | Theorems.hex_60.hex_84.Thm_P2M_Scott1980_Neighborhood_proj__comp_embedSnd_21365e718230
-- name    : P2M_Scott1980_Neighborhood_proj__comp_embedSnd_21365e718230
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:40:08.958299+00:00
-- url     : https://prove2.me/theorems/6084e6e5-1f92-4eaa-9dfa-b58395232241
-- title:
--   P2 M Scott1980 Neighborhood proj  comp embed Snd 21365e718230: P2 M Scott1980 Neighborhood proj  comp embed Snd 21365e718230
-- statement:
--   The P2 M Scott1980 Neighborhood proj  comp embed Snd 21365e718230 construction uses the P2 M Scott1980 Neighborhood proj  comp embed Snd 21365e718230 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L111-L114
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L111-L114

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem P2M_Scott1980_Neighborhood_proj__comp_embedSnd_21365e718230 : (proj₁ A B).comp (embedSnd A B) = idMap B := by sorry

alias «Scott1980».«Neighborhood».«proj₁_comp_embedSnd» := P2M_Scott1980_Neighborhood_proj__comp_embedSnd_21365e718230
