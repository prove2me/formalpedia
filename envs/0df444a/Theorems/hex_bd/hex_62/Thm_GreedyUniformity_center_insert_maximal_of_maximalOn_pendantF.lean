-- Prove2me | Theorems.hex_bd.hex_62.Thm_GreedyUniformity_center_insert_maximal_of_maximalOn_pendantF
-- name    : GreedyUniformity.center_insert_maximal_of_maximalOn_pendantF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:58:23.014644+00:00
-- url     : https://prove2.me/theorems/bd62c5ff-9d94-5e5a-b5d5-34280897567f
-- title:
--   Greedy Uniformity: center insert maximal of maximal On pendant F
-- statement:
--   The Greedy Uniformity construction uses the center insert maximal of maximal On pendant F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L33-L68
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OneLeaf.lean#L33-L68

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

theorem GreedyUniformity.center_insert_maximal_of_maximalOn_pendantF
    {y z : V} (hyz : G.Adj y z) {A : Finset V}
    (hA : IsMaximalIndependentOn G (pendantF G y z) A) :
    IsMaximalIndependent G (insert y A) := by sorry
