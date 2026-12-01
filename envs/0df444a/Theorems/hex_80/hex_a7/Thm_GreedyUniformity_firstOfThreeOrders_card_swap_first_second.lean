-- Prove2me | Theorems.hex_80.hex_a7.Thm_GreedyUniformity_firstOfThreeOrders_card_swap_first_second
-- name    : GreedyUniformity.firstOfThreeOrders_card_swap_first_second
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:52:38.170246+00:00
-- url     : https://prove2.me/theorems/80a7129b-4c7d-5904-8378-82a3c1822436
-- title:
--   Greedy Uniformity: first Of Three Orders card swap first second
-- statement:
--   The Greedy Uniformity construction uses the first Of Three Orders card swap first second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L62-L104
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L62-L104

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.firstOfThreeOrders_card_swap_first_second
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (firstOfThreeOrders a b c).card =
      (firstOfThreeOrders b a c).card := by sorry
