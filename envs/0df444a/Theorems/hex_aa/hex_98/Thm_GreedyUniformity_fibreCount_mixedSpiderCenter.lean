-- Prove2me | Theorems.hex_aa.hex_98.Thm_GreedyUniformity_fibreCount_mixedSpiderCenter
-- name    : GreedyUniformity.fibreCount_mixedSpiderCenter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:12:09.613411+00:00
-- url     : https://prove2.me/theorems/aa98117e-8583-5661-bbfd-905508d9f625
-- title:
--   Greedy Uniformity: fibre Count mixed Spider Center
-- statement:
--   The centre fibre is the disjoint sum of the exceptional classes.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L287-L304
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFibreCount.lean#L287-L304

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.fibreCount_mixedSpiderCenter :
    fibreCount (mixedSpider k l) (mixedSpiderCenterSet k l) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))),
        (mixedSpiderExceptionalOrders (l := l) S).card := by sorry
