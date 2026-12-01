-- Prove2me | Theorems.hex_a7.hex_4d.Thm_GreedyUniformity_maximalIndependentSetsContaining_card_eq_pendantF
-- name    : GreedyUniformity.maximalIndependentSetsContaining_card_eq_pendantF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:40.817704+00:00
-- url     : https://prove2.me/theorems/a74d3ba4-792e-561c-b84b-a2a1bbb16ed0
-- title:
--   Greedy Uniformity: maximal Independent Sets Containing card eq pendant F
-- statement:
--   The Greedy Uniformity construction uses the maximal Independent Sets Containing card eq pendant F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L90-L175
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L90-L175

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.maximalIndependentSetsContaining_card_eq_pendantF
    {y z : V} (hyz : G.Adj y z) :
    (maximalIndependentSetsContaining G y).card =
      (maximalIndependentSetsOn G (pendantF G y z)).card := by sorry
