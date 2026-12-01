-- Prove2me | Theorems.hex_9e.hex_6f.Thm_GreedyUniformity_leaf_z_insert_maximal_of_not_dominates_z
-- name    : GreedyUniformity.leaf_z_insert_maximal_of_not_dominates_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:58:47.820384+00:00
-- url     : https://prove2.me/theorems/9e6f65db-8014-5483-bc38-4c9d3cc245e7
-- title:
--   Greedy Uniformity: leaf z insert maximal of not dominates z
-- statement:
--   The Greedy Uniformity construction uses the leaf z insert maximal of not dominates z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L118-L175
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L118-L175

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

theorem GreedyUniformity.leaf_z_insert_maximal_of_not_dominates_z
    {y z x : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx : x ∈ pendantLeaves G y z)
    (hcard : (pendantLeaves G y z).card = 1)
    {A : Finset V}
    (hA : IsMaximalIndependentOn G (pendantF G y z) A)
    (hdom : ¬ ∃ a ∈ A, G.Adj a z) :
    IsMaximalIndependent G (insert x (insert z A)) := by sorry
