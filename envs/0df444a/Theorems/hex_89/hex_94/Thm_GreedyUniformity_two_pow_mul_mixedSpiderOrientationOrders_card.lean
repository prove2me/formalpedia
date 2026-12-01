-- Prove2me | Theorems.hex_89.hex_94.Thm_GreedyUniformity_two_pow_mul_mixedSpiderOrientationOrders_card
-- name    : GreedyUniformity.two_pow_mul_mixedSpiderOrientationOrders_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:10:38.676219+00:00
-- url     : https://prove2.me/theorems/899475c4-e260-5a12-aa3f-413a28ca5d72
-- title:
--   Greedy Uniformity: two pow mul mixed Spider Orientation Orders card
-- statement:
--   Exact orientation count: prescribing one relative order on every arm
--   costs a factor 2^k.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L247-L283
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L247-L283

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

theorem GreedyUniformity.two_pow_mul_mixedSpiderOrientationOrders_card
    (S : Finset (Fin k)) :
    2 ^ k * (mixedSpiderOrientationOrders (l := l) S).card =
      (vertexOrders (V := MixedSpiderVertex k l)).card := by sorry
