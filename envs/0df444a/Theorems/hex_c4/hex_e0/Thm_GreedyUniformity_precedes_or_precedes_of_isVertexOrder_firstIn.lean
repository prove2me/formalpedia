-- Prove2me | Theorems.hex_c4.hex_e0.Thm_GreedyUniformity_precedes_or_precedes_of_isVertexOrder_firstIn
-- name    : GreedyUniformity.precedes_or_precedes_of_isVertexOrder_firstIn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:12.128167+00:00
-- url     : https://prove2.me/theorems/c4e08e48-309f-5f21-94d4-f2a587e3325a
-- title:
--   Greedy Uniformity: precedes or precedes of is Vertex Order first In
-- statement:
--   The Greedy Uniformity construction uses the precedes or precedes of is Vertex Order first In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L28-L44
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L28-L44

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.precedes_or_precedes_of_isVertexOrder_firstIn
    {order : List V} (horder : IsVertexOrder order)
    {a b : V} (hab : a ≠ b) :
    Precedes order a b ∨ Precedes order b a := by sorry
