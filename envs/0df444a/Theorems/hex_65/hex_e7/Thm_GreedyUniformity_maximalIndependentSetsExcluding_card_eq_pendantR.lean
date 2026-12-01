-- Prove2me | Theorems.hex_65.hex_e7.Thm_GreedyUniformity_maximalIndependentSetsExcluding_card_eq_pendantR
-- name    : GreedyUniformity.maximalIndependentSetsExcluding_card_eq_pendantR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:45.421037+00:00
-- url     : https://prove2.me/theorems/65e71091-b7f9-5666-9d44-d3584c827702
-- title:
--   Greedy Uniformity: maximal Independent Sets Excluding card eq pendant R
-- statement:
--   The Greedy Uniformity construction uses the maximal Independent Sets Excluding card eq pendant R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L189-L303
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L189-L303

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

theorem GreedyUniformity.maximalIndependentSetsExcluding_card_eq_pendantR
    {y z : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hL : (pendantLeaves G y z).Nonempty) :
    (maximalIndependentSetsExcluding G y).card =
      (maximalIndependentSetsOn G (pendantR G y z)).card := by sorry
