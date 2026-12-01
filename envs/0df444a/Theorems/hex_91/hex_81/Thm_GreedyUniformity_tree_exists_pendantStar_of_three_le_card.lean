-- Prove2me | Theorems.hex_91.hex_81.Thm_GreedyUniformity_tree_exists_pendantStar_of_three_le_card
-- name    : GreedyUniformity.tree_exists_pendantStar_of_three_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:00:01.061478+00:00
-- url     : https://prove2.me/theorems/918105b6-7ed3-5440-9b13-bd6179ba274e
-- title:
--   Greedy Uniformity: tree exists pendant Star of three le card
-- statement:
--   Every finite tree on at least three vertices has the pendant-star
--   configuration needed for the local imbalance argument.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TreeA.lean#L90-L125
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TreeA.lean#L90-L125

module
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.tree_exists_pendantStar_of_three_le_card
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ x y z : V,
      G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧ G.degree x = 1 ∧
        ∀ w : V, G.Adj y w → w ≠ z → G.degree w = 1 := by sorry
