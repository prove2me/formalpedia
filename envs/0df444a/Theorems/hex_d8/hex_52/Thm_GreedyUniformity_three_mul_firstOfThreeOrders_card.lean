-- Prove2me | Theorems.hex_d8.hex_52.Thm_GreedyUniformity_three_mul_firstOfThreeOrders_card
-- name    : GreedyUniformity.three_mul_firstOfThreeOrders_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:56:05.006415+00:00
-- url     : https://prove2.me/theorems/d8527f39-814a-5cfb-870c-eb2b116511a5
-- title:
--   Greedy Uniformity: three mul first Of Three Orders card
-- statement:
--   The Greedy Uniformity construction uses the three mul first Of Three Orders card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L199-L217
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L199-L217

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.three_mul_firstOfThreeOrders_card
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 * (firstOfThreeOrders a b c).card =
      (vertexOrders (V := V)).card := by sorry
