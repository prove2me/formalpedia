-- Prove2me | Theorems.hex_90.hex_68.Thm_GlobalTheory_InvDifferentArith_orth_aut
-- name    : GlobalTheory.InvDifferentArith.orth_aut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:16:15.105231+00:00
-- url     : https://prove2.me/theorems/9068f219-9d1e-5aa7-844b-17f51b0fadb5
-- title:
--   Inv Different Arith: orth aut
-- statement:
--   The Inv Different Arith construction uses the orth aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTraceSeparatingElement.lean#L67-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTraceSeparatingElement.lean#L67-L97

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

theorem GlobalTheory.InvDifferentArith.orth_aut (φ₀ : E →+* C) (h : E ≃ₐ[ℚ] E) :
    ∑ k, φ₀ ((integralBasis E).traceDual k) * φ₀ (h (integralBasis E k)) = if h = 1 then 1 else 0 := by sorry
