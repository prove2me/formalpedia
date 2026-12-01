-- Prove2me | Theorems.hex_ba.hex_6e.Thm_GreedyUniformity_maximalIndependentSetsExcluding_card_le_two_mul_containing
-- name    : GreedyUniformity.maximalIndependentSetsExcluding_card_le_two_mul_containing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:56:08.50194+00:00
-- url     : https://prove2.me/theorems/ba6ed6d5-4c17-5370-ac9d-308a5273ac93
-- title:
--   Greedy Uniformity: maximal Independent Sets Excluding card le two mul containing
-- statement:
--   The Greedy Uniformity construction uses the maximal Independent Sets Excluding card le two mul containing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L305-L315
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L305-L315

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

theorem GreedyUniformity.maximalIndependentSetsExcluding_card_le_two_mul_containing
    {y z : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hL : (pendantLeaves G y z).Nonempty) :
    (maximalIndependentSetsExcluding G y).card ≤
      2 * (maximalIndependentSetsContaining G y).card := by sorry
