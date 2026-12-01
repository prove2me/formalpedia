-- Prove2me | Theorems.hex_ae.hex_29.Thm_GreedyUniformity_mixedSpiderCenterSet_not_mem_noncenter_image
-- name    : GreedyUniformity.mixedSpiderCenterSet_not_mem_noncenter_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:12:26.489911+00:00
-- url     : https://prove2.me/theorems/ae293d6d-2186-520b-820e-99a7ea70289f
-- title:
--   Greedy Uniformity: mixed Spider Center Set not mem noncenter image
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Center Set not mem noncenter image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBias.lean#L15-L25
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBias.lean#L15-L25

module
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderCenterSet_not_mem_noncenter_image :
    mixedSpiderCenterSet k l ∉
      (Finset.univ : Finset (Finset (Fin k))).map
        (mixedSpiderNoncenterEmbedding (k := k) (l := l)) := by sorry
