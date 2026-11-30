-- Prove2me | Theorems.hex_84.hex_81.Thm_Scott1980_Neighborhood_botStrict_rel
-- name    : Scott1980.Neighborhood.botStrict_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:40:56.930751+00:00
-- url     : https://prove2.me/theorems/848106fd-3a2f-5b47-b0f1-5de3d0b4bdf8
-- title:
--   Neighborhood: bot Strict rel
-- statement:
--   The strict map represented by `⊥` of the strict function space relates `X` to `Y` exactly when
--   `X` is a neighbourhood and `Y` is the master output: it is the constant-`⊥` (least) strict map.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem616.lean#L74-L85
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem616.lean#L74-L85

import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_8e.hex_87.Def_Scott1980_Neighborhood_Proposition67
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
import Definitions.hex_29.hex_16.Def_Scott1980_Neighborhood_Theorem616
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w

theorem Scott1980.Neighborhood.botStrict_rel {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
    {X : Set α} {Y : Set β} :
    (toStrictMap (strictFun V₀ V₁).bot).1.rel X Y ↔ V₀.mem X ∧ Y = V₁.master := by sorry
