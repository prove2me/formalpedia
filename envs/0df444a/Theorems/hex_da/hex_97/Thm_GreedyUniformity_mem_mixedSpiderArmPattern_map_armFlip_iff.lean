-- Prove2me | Theorems.hex_da.hex_97.Thm_GreedyUniformity_mem_mixedSpiderArmPattern_map_armFlip_iff
-- name    : GreedyUniformity.mem_mixedSpiderArmPattern_map_armFlip_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:51.859879+00:00
-- url     : https://prove2.me/theorems/da9751a1-a4aa-5592-b63f-97386f62a114
-- title:
--   Greedy Uniformity: mem mixed Spider Arm Pattern map arm Flip iff
-- statement:
--   Flipping an arm toggles exactly its membership in the orientation pattern.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L136-L164
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L136-L164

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
variable {k l : ℕ}

theorem GreedyUniformity.mem_mixedSpiderArmPattern_map_armFlip_iff
    {order : List (MixedSpiderVertex k l)}
    (horder : IsVertexOrder order)
    (D : Finset (Fin k)) (i : Fin k) :
    i ∈ mixedSpiderArmPattern (order.map (mixedSpiderArmFlip (l := l) D)) ↔
      ((i ∈ D ∧ i ∉ mixedSpiderArmPattern order) ∨
        (i ∉ D ∧ i ∈ mixedSpiderArmPattern order)) := by sorry
