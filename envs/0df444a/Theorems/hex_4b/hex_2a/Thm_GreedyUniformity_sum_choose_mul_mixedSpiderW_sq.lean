-- Prove2me | Theorems.hex_4b.hex_2a.Thm_GreedyUniformity_sum_choose_mul_mixedSpiderW_sq
-- name    : GreedyUniformity.sum_choose_mul_mixedSpiderW_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:13:17.809891+00:00
-- url     : https://prove2.me/theorems/4b2af5f8-d962-59a6-93b2-b8d8f7643656
-- title:
--   Greedy Uniformity: sum choose mul mixed Spider W sq
-- statement:
--   Exact unnormalised second moment of W=2J-k under binomial weights.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMoments.lean#L14-L82
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMoments.lean#L14-L82

module
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.sum_choose_mul_mixedSpiderW_sq (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℚ) * mixedSpiderW k j ^ 2) =
      (k : ℚ) * (2 ^ k : ℚ) := by sorry
