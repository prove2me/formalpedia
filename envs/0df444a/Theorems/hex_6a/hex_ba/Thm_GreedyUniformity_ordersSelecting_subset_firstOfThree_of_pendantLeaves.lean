-- Prove2me | Theorems.hex_6a.hex_ba.Thm_GreedyUniformity_ordersSelecting_subset_firstOfThree_of_pendantLeaves
-- name    : GreedyUniformity.ordersSelecting_subset_firstOfThree_of_pendantLeaves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:57:00.27587+00:00
-- url     : https://prove2.me/theorems/6abaa3e2-e93e-5802-bb44-b9e8973b61ff
-- title:
--   Greedy Uniformity: orders Selecting subset first Of Three of pendant Leaves
-- statement:
--   The Greedy Uniformity construction uses the orders Selecting subset first Of Three of pendant Leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean#L37-L51
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean#L37-L51

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.ordersSelecting_subset_firstOfThree_of_pendantLeaves
    {y z x₁ x₂ : V}
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx₁ : x₁ ∈ pendantLeaves G y z)
    (hx₂ : x₂ ∈ pendantLeaves G y z) :
    ordersSelecting G y ⊆ firstOfThreeOrders y x₁ x₂ := by sorry
