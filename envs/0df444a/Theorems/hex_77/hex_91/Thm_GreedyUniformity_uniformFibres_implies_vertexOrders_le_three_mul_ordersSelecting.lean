-- Prove2me | Theorems.hex_77.hex_91.Thm_GreedyUniformity_uniformFibres_implies_vertexOrders_le_three_mul_ordersSelecting
-- name    : GreedyUniformity.uniformFibres_implies_vertexOrders_le_three_mul_ordersSelecting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:56:11.351126+00:00
-- url     : https://prove2.me/theorems/7791ee0c-7c03-5926-ab14-5e4ca9125ab4
-- title:
--   Greedy Uniformity: uniform Fibres implies vertex Orders le three mul orders Selecting
-- statement:
--   The Greedy Uniformity construction uses the uniform Fibres implies vertex Orders le three mul orders Selecting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Marginal.lean#L79-L130
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Marginal.lean#L79-L130

module
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.uniformFibres_implies_vertexOrders_le_three_mul_ordersSelecting
    (G : SimpleGraph V) (y : V)
    (hcount :
      (maximalIndependentSetsExcluding G y).card ≤
        2 * (maximalIndependentSetsContaining G y).card)
    (hU : UniformFibres G) :
    (vertexOrders (V := V)).card ≤ 3 * (ordersSelecting G y).card := by sorry
