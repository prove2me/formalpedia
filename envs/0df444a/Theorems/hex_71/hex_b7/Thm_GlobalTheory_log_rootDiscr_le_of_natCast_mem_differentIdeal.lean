-- Prove2me | Theorems.hex_71.hex_b7.Thm_GlobalTheory_log_rootDiscr_le_of_natCast_mem_differentIdeal
-- name    : GlobalTheory.log_rootDiscr_le_of_natCast_mem_differentIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:38:20.881079+00:00
-- url     : https://prove2.me/theorems/71b7990c-18c5-4364-bdf1-d742fa8c714f
-- title:
--   Global Theory: log root Discr le of nat Cast mem different Ideal
-- statement:
--   The Global Theory construction uses the log root Discr le of nat Cast mem different Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LogRootDiscrLeOfNatCastMemDifferentIdeal.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LogRootDiscrLeOfNatCastMemDifferentIdeal.lean#L8-L36

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
open GlobalTheory

theorem GlobalTheory.log_rootDiscr_le_of_natCast_mem_differentIdeal : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (N : ℕ), 0 < N → (N : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) → Real.log |((discr L : ℤ) : ℝ)| / Module.finrank ℚ L ≤ Real.log |((discr K : ℤ) : ℝ)| / Module.finrank ℚ K + Real.log N := by sorry
