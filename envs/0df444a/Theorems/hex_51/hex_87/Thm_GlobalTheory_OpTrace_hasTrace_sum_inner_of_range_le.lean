-- Prove2me | Theorems.hex_51.hex_87.Thm_GlobalTheory_OpTrace_hasTrace_sum_inner_of_range_le
-- name    : GlobalTheory.OpTrace.hasTrace_sum_inner_of_range_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:05:49.500269+00:00
-- url     : https://prove2.me/theorems/5187564a-3c31-40c1-9904-af7957a91e0f
-- title:
--   Op Trace: has Trace sum inner of range le
-- statement:
--   The Op Trace construction uses the has Trace sum inner of range le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTraceSumInnerOfRangeLe.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTraceSumInnerOfRangeLe.lean#L6-L17

import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_97.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraceSumInnerOfRangeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.OpTrace

theorem GlobalTheory.OpTrace.hasTrace_sum_inner_of_range_le (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [CompleteSpace U] (L : Submodule ℂ U) [FiniteDimensional ℂ L] (T : U →L[ℂ] U)
    (hT : ∀ u, T u ∈ L) :
    HasTrace T (∑ j, inner ℂ (stdOrthonormalBasis ℂ L j : U)
      (T (stdOrthonormalBasis ℂ L j : U))) := by sorry
