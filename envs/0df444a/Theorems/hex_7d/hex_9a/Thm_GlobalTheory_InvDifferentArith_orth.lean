-- Prove2me | Theorems.hex_7d.hex_9a.Thm_GlobalTheory_InvDifferentArith_orth
-- name    : GlobalTheory.InvDifferentArith.orth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:06:28.854205+00:00
-- url     : https://prove2.me/theorems/7d9a0a8e-0cff-5a63-955b-74cd9029c75e
-- title:
--   Inv Different Arith: orth
-- statement:
--   The Inv Different Arith construction uses the orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTraceSeparatingElement.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTraceSeparatingElement.lean#L99-L104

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

theorem GlobalTheory.InvDifferentArith.orth (φ₀ σ : E →+* C) :
    ∑ k, φ₀ ((integralBasis E).traceDual k) * σ (integralBasis E k) = if σ = φ₀ then 1 else 0 := by sorry
