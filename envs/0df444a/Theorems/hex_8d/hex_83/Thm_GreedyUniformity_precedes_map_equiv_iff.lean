-- Prove2me | Theorems.hex_8d.hex_83.Thm_GreedyUniformity_precedes_map_equiv_iff
-- name    : GreedyUniformity.precedes_map_equiv_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:56.376164+00:00
-- url     : https://prove2.me/theorems/8d832d71-0f13-5d51-a5d5-e361b292ef37
-- title:
--   Greedy Uniformity: precedes map equiv iff
-- statement:
--   Precedence is transported exactly by a permutation of vertex labels.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L16-L28
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L16-L28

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

theorem GreedyUniformity.precedes_map_equiv_iff
    (σ : Equiv.Perm V) (order : List V) (x y : V) :
    Precedes (order.map σ) (σ x) (σ y) ↔ Precedes order x y := by sorry
