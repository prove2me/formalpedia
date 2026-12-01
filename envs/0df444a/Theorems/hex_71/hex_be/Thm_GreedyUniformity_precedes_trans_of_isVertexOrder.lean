-- Prove2me | Theorems.hex_71.hex_be.Thm_GreedyUniformity_precedes_trans_of_isVertexOrder
-- name    : GreedyUniformity.precedes_trans_of_isVertexOrder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:49.450367+00:00
-- url     : https://prove2.me/theorems/71be5583-498b-513a-b6ae-9e974e9292ae
-- title:
--   Greedy Uniformity: precedes trans of is Vertex Order
-- statement:
--   The Greedy Uniformity construction uses the precedes trans of is Vertex Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L15-L31
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L15-L31

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.precedes_trans_of_isVertexOrder
    {V : Type*} [Fintype V] [DecidableEq V]
    {order : List V} (horder : IsVertexOrder order)
    {x y z : V} (hxy : Precedes order x y)
    (hyz : Precedes order y z) :
    Precedes order x z := by sorry
