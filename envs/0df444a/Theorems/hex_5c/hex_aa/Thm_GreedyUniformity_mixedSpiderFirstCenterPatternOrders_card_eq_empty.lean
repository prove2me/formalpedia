-- Prove2me | Theorems.hex_5c.hex_aa.Thm_GreedyUniformity_mixedSpiderFirstCenterPatternOrders_card_eq_empty
-- name    : GreedyUniformity.mixedSpiderFirstCenterPatternOrders_card_eq_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:37.26121+00:00
-- url     : https://prove2.me/theorems/5caacf4a-28f4-5841-8882-c3d8115b4fbc
-- title:
--   Greedy Uniformity: mixed Spider First Center Pattern Orders card eq empty
-- statement:
--   Inside the centre-first orders for R_S, all arm patterns are equinumerous.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean#L37-L61
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean#L37-L61

module
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderFirstCenterPatternOrders_card_eq_empty
    (S T : Finset (Fin k)) :
    (mixedSpiderFirstCenterPatternOrders (l := l) S T).card =
      (mixedSpiderFirstCenterPatternOrders (l := l) S ∅).card := by sorry
