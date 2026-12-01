-- Prove2me | Theorems.hex_6b.hex_00.Thm_GreedyUniformity_mixedSpider_armPatterns_card
-- name    : GreedyUniformity.mixedSpider_armPatterns_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:03.475018+00:00
-- url     : https://prove2.me/theorems/6b00ca5c-c2a0-55b9-aedf-b175172f25c8
-- title:
--   Greedy Uniformity: mixed Spider arm Patterns card
-- statement:
--   There are exactly binom(k,j) arm patterns of type j.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L59-L63
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L59-L63

module
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Mathlib.Data.Nat.Choose.Sum
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_armPatterns_card
    (k j : ℕ) :
    ((Finset.univ : Finset (Finset (Fin k))).filter
      (fun S => S.card = j)).card = k.choose j := by sorry
