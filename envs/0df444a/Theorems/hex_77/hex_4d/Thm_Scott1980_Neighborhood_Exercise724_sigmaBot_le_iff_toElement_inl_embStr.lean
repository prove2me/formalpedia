-- Prove2me | Theorems.hex_77.hex_4d.Thm_Scott1980_Neighborhood_Exercise724_sigmaBot_le_iff_toElement_inl_embStr
-- name    : Scott1980.Neighborhood.Exercise724.sigmaBot_le_iff_toElement_inl_embStr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:36:03.409458+00:00
-- url     : https://prove2.me/theorems/774ded23-6ef1-5454-aba0-bd19d5d850ba
-- title:
--   Exercise724: sigma Bot le iff to Element inl emb Str
-- statement:
--   **The connection between `B` and `L`, at the level of finite elements.** `σ⊥ ⊑ τ⊥` in `|B|`
--   iff the corresponding `L`-elements (`toElement` applied to the embedded addresses) are `⊑`-related
--   in `|L|` — `B`'s finite elements embed order-isomorphically into `L`'s.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L874-L880
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L874-L880

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive

theorem Scott1980.Neighborhood.Exercise724.sigmaBot_le_iff_toElement_inl_embStr (σ τ : ExampleB.Str) :
    ExampleB.sigmaBot σ ≤ ExampleB.sigmaBot τ ↔
      toElement (Sum.inl (embStr σ)) ≤ toElement (Sum.inl (embStr τ)) := by sorry
