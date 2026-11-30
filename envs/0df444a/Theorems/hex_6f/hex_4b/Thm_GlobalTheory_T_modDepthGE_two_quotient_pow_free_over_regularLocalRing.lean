-- Prove2me | Theorems.hex_6f.hex_4b.Thm_GlobalTheory_T_modDepthGE_two_quotient_pow_free_over_regularLocalRing
-- name    : GlobalTheory.T.modDepthGE_two_quotient_pow_free_over_regularLocalRing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:32:48.056584+00:00
-- url     : https://prove2.me/theorems/6f4b62ab-a718-4268-8c11-29c17ee25802
-- title:
--   T: mod Depth GE two quotient pow free over regular Local Ring
-- statement:
--   The T construction uses the mod Depth GE two quotient pow free over regular Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoQuotientPowFreeOverRegularLocalRingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoQuotientPowFreeOverRegularLocalRingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoQuotientPowFreeOverRegularLocalRing
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_07.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoQuotientPowFreeOverRegularLocalRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modDepthGE_two_quotient_pow_free_over_regularLocalRing : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], 3 ≤ ringKrullDim R → ∀ f ∈ maximalIdeal R, f ≠ 0 → ∀ (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Free R B] [Nontrivial B] (k : ℕ), 1 ≤ k → ReciprocityTheory.CA.ModDepthGE R (B ⧸ (Ideal.span {f}).map (algebraMap R B) ^ k) 2 := by sorry
