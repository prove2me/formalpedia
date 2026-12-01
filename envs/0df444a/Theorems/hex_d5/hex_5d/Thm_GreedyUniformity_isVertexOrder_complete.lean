-- Prove2me | Theorems.hex_d5.hex_5d.Thm_GreedyUniformity_isVertexOrder_complete
-- name    : GreedyUniformity.isVertexOrder_complete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:45:38.584754+00:00
-- url     : https://prove2.me/theorems/d55ddcd8-6f6a-5127-8f18-88393e75055a
-- title:
--   Greedy Uniformity: is Vertex Order complete
-- statement:
--   The Greedy Uniformity construction uses the is Vertex Order complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L92-L96
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Basic.lean#L92-L96

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.isVertexOrder_complete {l : List V} (hl : IsVertexOrder l) :
    ∀ v : V, v ∈ l := by sorry
