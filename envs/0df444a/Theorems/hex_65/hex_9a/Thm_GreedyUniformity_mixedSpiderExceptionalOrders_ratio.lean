-- Prove2me | Theorems.hex_65.hex_9a.Thm_GreedyUniformity_mixedSpiderExceptionalOrders_ratio
-- name    : GreedyUniformity.mixedSpiderExceptionalOrders_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:59.277828+00:00
-- url     : https://prove2.me/theorems/659a7b8d-8026-5829-a0cc-632b35c3407e
-- title:
--   Greedy Uniformity: mixed Spider Exceptional Orders ratio
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Exceptional Orders ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderProbability.lean#L32-L49
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderProbability.lean#L32-L49

module
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderExceptionalOrders_ratio
    (S : Finset (Fin k)) :
    ((mixedSpiderExceptionalOrders (l := l) S).card : ℚ) /
        ((vertexOrders (V := MixedSpiderVertex k l)).card : ℚ) =
      1 /
        ((2 ^ k : ℚ) * (l + 2 * S.card + 1 : ℚ)) := by sorry
