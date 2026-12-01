-- Prove2me | Theorems.hex_54.hex_c5.Thm_GreedyUniformity_two_pow_mul_mixedSpiderFirstCenterPatternOrders_card
-- name    : GreedyUniformity.two_pow_mul_mixedSpiderFirstCenterPatternOrders_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:22.161732+00:00
-- url     : https://prove2.me/theorems/54c591ce-6e8c-5e3e-8ecf-a97b8aa91c19
-- title:
--   Greedy Uniformity: two pow mul mixed Spider First Center Pattern Orders card
-- statement:
--   Restricting to one arm pattern costs a factor 2^k even after conditioning
--   on the centre being first in R_S.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean#L65-L110
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean#L65-L110

module
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.two_pow_mul_mixedSpiderFirstCenterPatternOrders_card
    (S T : Finset (Fin k)) :
    2 ^ k *
        (mixedSpiderFirstCenterPatternOrders (l := l) S T).card =
      (firstInFinsetOrders
        (mixedSpiderRelevant (l := l) S)
        (mixedSpiderRelevant_nonempty S) center).card := by sorry
