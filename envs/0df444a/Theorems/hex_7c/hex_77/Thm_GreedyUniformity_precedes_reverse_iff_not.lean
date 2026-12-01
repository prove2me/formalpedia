-- Prove2me | Theorems.hex_7c.hex_77.Thm_GreedyUniformity_precedes_reverse_iff_not
-- name    : GreedyUniformity.precedes_reverse_iff_not
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:08:12.074251+00:00
-- url     : https://prove2.me/theorems/7c778a37-f476-5a81-bb0d-3140c9445b1f
-- title:
--   Greedy Uniformity: precedes reverse iff not
-- statement:
--   The Greedy Uniformity construction uses the precedes reverse iff not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L62-L72
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L62-L72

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

theorem GreedyUniformity.precedes_reverse_iff_not
    {order : List V} (horder : IsVertexOrder order)
    {x y : V} (hxy : x ≠ y) :
    Precedes order y x ↔ ¬ Precedes order x y := by sorry
