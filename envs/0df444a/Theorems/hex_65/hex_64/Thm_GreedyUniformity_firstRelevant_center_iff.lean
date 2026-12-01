-- Prove2me | Theorems.hex_65.hex_64.Thm_GreedyUniformity_firstRelevant_center_iff
-- name    : GreedyUniformity.firstRelevant_center_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:26.185307+00:00
-- url     : https://prove2.me/theorems/65641a8e-17e2-59fb-92da-a2362d7a69a3
-- title:
--   Greedy Uniformity: first Relevant center iff
-- statement:
--   Under arm pattern S, centre-first in R_S is equivalent to the centre
--   preceding every direct leaf and every selected inner arm vertex.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L67-L108
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L67-L108

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.firstRelevant_center_iff
    {S : Finset (Fin k)} {order : List (MixedSpiderVertex k l)}
    (horder : IsVertexOrder order)
    (hpat : mixedSpiderArmPattern order = S) :
    firstInFinset (mixedSpiderRelevant (l := l) S)
        (mixedSpiderRelevant_nonempty S) order = center ↔
      (∀ r : Fin l, Precedes order center (leaf r)) ∧
      (∀ i ∈ S, Precedes order center (inner i)) := by sorry
