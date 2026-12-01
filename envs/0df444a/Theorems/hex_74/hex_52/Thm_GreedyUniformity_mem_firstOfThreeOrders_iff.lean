-- Prove2me | Theorems.hex_74.hex_52.Thm_GreedyUniformity_mem_firstOfThreeOrders_iff
-- name    : GreedyUniformity.mem_firstOfThreeOrders_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:52:37.058003+00:00
-- url     : https://prove2.me/theorems/7452a197-6684-5b33-b55e-0ac55e818a59
-- title:
--   Greedy Uniformity: mem first Of Three Orders iff
-- statement:
--   The Greedy Uniformity construction uses the mem first Of Three Orders iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L44-L48
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L44-L48

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.mem_firstOfThreeOrders_iff {a b c : V} {l : List V} :
    l ∈ firstOfThreeOrders a b c ↔
      IsVertexOrder l ∧ l.idxOf a < l.idxOf b ∧ l.idxOf a < l.idxOf c := by sorry
