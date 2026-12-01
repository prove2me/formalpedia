-- Prove2me | Theorems.hex_68.hex_5f.Thm_GreedyUniformity_mem_mixedSpiderFirstCenterPatternOrders_iff
-- name    : GreedyUniformity.mem_mixedSpiderFirstCenterPatternOrders_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:08.041743+00:00
-- url     : https://prove2.me/theorems/685f71f4-c080-5889-8b20-df365d2d9fcd
-- title:
--   Greedy Uniformity: mem mixed Spider First Center Pattern Orders iff
-- statement:
--   The Greedy Uniformity construction uses the mem mixed Spider First Center Pattern Orders iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean#L25-L34
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean#L25-L34

module
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mem_mixedSpiderFirstCenterPatternOrders_iff
    {S T : Finset (Fin k)} {order : List (MixedSpiderVertex k l)} :
    order ∈ mixedSpiderFirstCenterPatternOrders (l := l) S T ↔
      IsVertexOrder order ∧
        firstInFinset (mixedSpiderRelevant (l := l) S)
          (mixedSpiderRelevant_nonempty S) order = center ∧
        mixedSpiderArmPattern order = T := by sorry
