-- Prove2me | Theorems.hex_7c.hex_0d.Thm_GreedyUniformity_firstInFinsetOrders_card_eq
-- name    : GreedyUniformity.firstInFinsetOrders_card_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:30.408289+00:00
-- url     : https://prove2.me/theorems/7c0d370a-3706-50dc-9bd7-1bf88fbdcf6f
-- title:
--   Greedy Uniformity: first In Finset Orders card eq
-- statement:
--   The Greedy Uniformity construction uses the first In Finset Orders card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L161-L191
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/FirstInFinset.lean#L161-L191

module
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Mathlib.Order.WellFounded
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.firstInFinsetOrders_card_eq
    {R : Finset V} (hR : R.Nonempty)
    {a b : V} (ha : a ∈ R) (hb : b ∈ R) :
    (firstInFinsetOrders R hR a).card =
      (firstInFinsetOrders R hR b).card := by sorry
