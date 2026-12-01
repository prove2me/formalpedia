-- Prove2me | Theorems.hex_67.hex_e7.Thm_GreedyUniformity_mixedSpider_tuned_denom_eq
-- name    : GreedyUniformity.mixedSpider_tuned_denom_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:28.836045+00:00
-- url     : https://prove2.me/theorems/67e77fc2-8eab-507d-8dda-bb09d711675b
-- title:
--   Greedy Uniformity: mixed Spider tuned denom eq
-- statement:
--   For j<=k, the tuned denominator is exactly A+W after casting to Q.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean#L39-L48
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean#L39-L48

module
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_tuned_denom_eq
    {k j : ℕ} (hj : j ≤ k) :
    (mixedSpiderDenom (mixedSpiderTunedL k) j : ℚ) =
      mixedSpiderA k + mixedSpiderW k j := by sorry
