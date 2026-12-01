-- Prove2me | Theorems.hex_4b.hex_26.Thm_GreedyUniformity_mixedSpiderOrientationOrders_ratio
-- name    : GreedyUniformity.mixedSpiderOrientationOrders_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:12:11.851001+00:00
-- url     : https://prove2.me/theorems/4b260600-3bb3-5d0f-9a8b-7d992f2efde3
-- title:
--   Greedy Uniformity: mixed Spider Orientation Orders ratio
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Orientation Orders ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderProbability.lean#L15-L30
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderProbability.lean#L15-L30

module
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderOrientationOrders_ratio
    (S : Finset (Fin k)) :
    ((mixedSpiderOrientationOrders (l := l) S).card : ℚ) /
        ((vertexOrders (V := MixedSpiderVertex k l)).card : ℚ) =
      1 / (2 ^ k : ℚ) := by sorry
