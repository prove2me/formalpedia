-- Prove2me | Theorems.hex_9b.hex_4c.Thm_GreedyUniformity_mixedSpiderN_pos
-- name    : GreedyUniformity.mixedSpiderN_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:03.286988+00:00
-- url     : https://prove2.me/theorems/9b4ce974-1f00-50f9-a6fc-04f7fe5bad61
-- title:
--   Greedy Uniformity: mixed Spider N pos
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider N pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L30-L31
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L30-L31

module
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Mathlib.Data.Nat.Choose.Sum
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpiderN_pos (k : ℕ) : 0 < mixedSpiderN k := by sorry
