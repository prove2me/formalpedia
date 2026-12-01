-- Prove2me | Theorems.hex_8f.hex_5c.Thm_GreedyUniformity_precedes_or_precedes_of_isVertexOrder
-- name    : GreedyUniformity.precedes_or_precedes_of_isVertexOrder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:08:11.051754+00:00
-- url     : https://prove2.me/theorems/8f5c5812-a690-571e-9289-62cd1f1294bc
-- title:
--   Greedy Uniformity: precedes or precedes of is Vertex Order
-- statement:
--   Two distinct vertices in a complete vertex order occur in exactly one
--   relative orientation.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L32-L49
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L32-L49

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.precedes_or_precedes_of_isVertexOrder
    {order : List V} (horder : IsVertexOrder order)
    {x y : V} (hxy : x ≠ y) :
    Precedes order x y ∨ Precedes order y x := by sorry
