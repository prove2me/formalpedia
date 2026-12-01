-- Prove2me | Theorems.hex_a5.hex_10.Thm_GreedyUniformity_exists_fibre_order_with_adjacent_prefix
-- name    : GreedyUniformity.exists_fibre_order_with_adjacent_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:59:02.134847+00:00
-- url     : https://prove2.me/theorems/a5104668-3a5a-5e17-8f3d-9e950a8e64ec
-- title:
--   Greedy Uniformity: exists fibre order with adjacent prefix
-- statement:
--   The Greedy Uniformity construction uses the exists fibre order with adjacent prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L179-L240
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L179-L240

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.exists_fibre_order_with_adjacent_prefix
    {I : Finset V} (hI : IsMaximalIndependent G I)
    {v w : V} (hv : v ∈ I) (hw : w ∉ I) (hvw : G.Adj v w) :
    ∃ l ∈ fibre G I, ∃ t : List V, l = v :: w :: t := by sorry
