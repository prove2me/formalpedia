-- Prove2me | Theorems.hex_af.hex_12.Thm_GreedyUniformity_mixedSpiderOrientationOrders_card_eq_empty
-- name    : GreedyUniformity.mixedSpiderOrientationOrders_card_eq_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:08:38.501726+00:00
-- url     : https://prove2.me/theorems/af12e1c3-1ca8-566e-8e2d-1ddf273f6005
-- title:
--   Greedy Uniformity: mixed Spider Orientation Orders card eq empty
-- statement:
--   All 2^k arm-orientation classes have the same number of vertex orders.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L219-L243
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L219-L243

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderOrientationOrders_card_eq_empty
    (S : Finset (Fin k)) :
    (mixedSpiderOrientationOrders (l := l) S).card =
      (mixedSpiderOrientationOrders (k := k) (l := l)
        (∅ : Finset (Fin k))).card := by sorry
