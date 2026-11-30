-- Prove2me | Theorems.hex_9a.hex_e0.Thm_GlobalTheory_T_smoothedEisensteinFxCoefficientSeq_one_mem_subring
-- name    : GlobalTheory.T.smoothedEisensteinFxCoefficientSeq_one_mem_subring
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:39:02.247331+00:00
-- url     : https://prove2.me/theorems/9ae0ee29-852a-5e28-97c0-e6080e2006b1
-- title:
--   T: smoothed Eisenstein Fx Coefficient Seq one mem subring
-- statement:
--   The T construction uses the smoothed Eisenstein Fx Coefficient Seq one mem subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedEisensteinFxCoefficientSeqOneMemSubringStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedEisensteinFxCoefficientSeqOneMemSubringStatement.lean#L5-L6

import Mathlib
import Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxCoefficientSeqOneMemSubring
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxCoefficientSeqOneMemSubringStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smoothedEisensteinFxCoefficientSeq_one_mem_subring : ∀ (K : Type) [Field K] [CharZero K] (R : Subring K) (c M : ℕ) (ζ : K) (a b : ℤ), 0 < M → Nat.Coprime c M → ¬ (M : ℤ) ∣ a → ζ ^ b ∈ R → ζ ^ (-b) ∈ R → ∀ n : ℕ, GlobalTheory.KummerEisensteinGalois.smF (c : ℤ) 1 M ζ a b n ∈ R := by sorry
