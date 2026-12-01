-- Prove2me | Theorems.hex_6c.hex_1c.Thm_GreedyUniformity_mixedSpiderDenom_pos
-- name    : GreedyUniformity.mixedSpiderDenom_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:06.465157+00:00
-- url     : https://prove2.me/theorems/6c1c0c1f-f5dd-54f3-a1cd-ad5903566874
-- title:
--   Greedy Uniformity: mixed Spider Denom pos
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Denom pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L33-L34
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L33-L34

module
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Mathlib.Data.Nat.Choose.Sum
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpiderDenom_pos (l j : ℕ) : 0 < mixedSpiderDenom l j := by sorry
