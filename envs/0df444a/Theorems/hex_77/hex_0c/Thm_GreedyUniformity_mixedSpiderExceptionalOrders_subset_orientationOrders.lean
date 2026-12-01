-- Prove2me | Theorems.hex_77.hex_0c.Thm_GreedyUniformity_mixedSpiderExceptionalOrders_subset_orientationOrders
-- name    : GreedyUniformity.mixedSpiderExceptionalOrders_subset_orientationOrders
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:30.067159+00:00
-- url     : https://prove2.me/theorems/770c011b-83a9-5de0-aab7-f9421ed96ab4
-- title:
--   Greedy Uniformity: mixed Spider Exceptional Orders subset orientation Orders
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Exceptional Orders subset orientation Orders property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L233-L240
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L233-L240

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderExceptionalOrders_subset_orientationOrders
    (S : Finset (Fin k)) :
    mixedSpiderExceptionalOrders (l := l) S ⊆
      mixedSpiderOrientationOrders (l := l) S := by sorry
