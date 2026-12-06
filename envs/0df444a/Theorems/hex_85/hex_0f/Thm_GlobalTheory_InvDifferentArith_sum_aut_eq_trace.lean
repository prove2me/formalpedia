-- Prove2me | Theorems.hex_85.hex_0f.Thm_GlobalTheory_InvDifferentArith_sum_aut_eq_trace
-- name    : GlobalTheory.InvDifferentArith.sum_aut_eq_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:59:07.472176+00:00
-- url     : https://prove2.me/theorems/850fcc4d-9515-5bd1-bf13-fe22605b4bd6
-- title:
--   Inv Different Arith: sum aut eq trace
-- statement:
--   The Inv Different Arith construction uses the sum aut eq trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTraceSeparatingElement.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTraceSeparatingElement.lean#L32-L39

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit Classical
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.InvDifferentArith
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {C : Type} [Field C] [CharZero C]

theorem GlobalTheory.InvDifferentArith.sum_aut_eq_trace (φ₀ : E →+* C) (x : E) :
    ∑ g : E ≃ₐ[ℚ] E, φ₀ (g x) = algebraMap ℚ C (Algebra.trace ℚ E x) := by sorry
