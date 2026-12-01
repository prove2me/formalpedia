-- Prove2me | Theorems.hex_c8.hex_c4.Thm_GreedyUniformity_two_pow_le_mixedSpiderTunedOrder
-- name    : GreedyUniformity.two_pow_le_mixedSpiderTunedOrder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:41:01.228508+00:00
-- url     : https://prove2.me/theorems/c8c4da7f-4ff6-53d6-8ff7-f3e5896ff966
-- title:
--   Greedy Uniformity: two pow le mixed Spider Tuned Order
-- statement:
--   The Greedy Uniformity construction uses the two pow le mixed Spider Tuned Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L22-L25
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L22-L25

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.two_pow_le_mixedSpiderTunedOrder (k : ℕ) :
    2 ^ k ≤ mixedSpiderTunedOrder k := by sorry
