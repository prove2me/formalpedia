-- Prove2me | Theorems.hex_64.hex_c4.Thm_GreedyUniformity_vertexOrders_card
-- name    : GreedyUniformity.vertexOrders_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:02.43758+00:00
-- url     : https://prove2.me/theorems/64c4accc-6151-5d61-a8db-67c4de6538a6
-- title:
--   Greedy Uniformity: vertex Orders card
-- statement:
--   The Greedy Uniformity construction uses the vertex Orders card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L16-L22
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L16-L22

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.vertexOrders_card :
    (vertexOrders (V := V)).card = (Fintype.card V).factorial := by sorry
