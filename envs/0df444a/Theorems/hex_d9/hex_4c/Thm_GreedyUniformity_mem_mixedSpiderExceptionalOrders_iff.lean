-- Prove2me | Theorems.hex_d9.hex_4c.Thm_GreedyUniformity_mem_mixedSpiderExceptionalOrders_iff
-- name    : GreedyUniformity.mem_mixedSpiderExceptionalOrders_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:00.734533+00:00
-- url     : https://prove2.me/theorems/d94c6c0a-83f3-5f6d-bc19-15f42cccf334
-- title:
--   Greedy Uniformity: mem mixed Spider Exceptional Orders iff
-- statement:
--   The Greedy Uniformity construction uses the mem mixed Spider Exceptional Orders iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean#L119-L126
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean#L119-L126

module
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mem_mixedSpiderExceptionalOrders_iff
    {S : Finset (Fin k)} {order : List (MixedSpiderVertex k l)} :
    order ∈ mixedSpiderExceptionalOrders (l := l) S ↔
      IsVertexOrder order ∧
        firstInFinset (mixedSpiderRelevant (l := l) S)
          (mixedSpiderRelevant_nonempty S) order = center ∧
        mixedSpiderArmPattern order = S := by sorry
