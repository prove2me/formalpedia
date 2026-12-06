-- Prove2me | Theorems.hex_5d.hex_7d.Thm_GlobalTheory_InvDifferentArith_trace_mul_traceDual
-- name    : GlobalTheory.InvDifferentArith.trace_mul_traceDual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:05:56.433726+00:00
-- url     : https://prove2.me/theorems/5d7d5a2d-a502-5b3d-b0a3-bf83c323ac8e
-- title:
--   Inv Different Arith: trace mul trace Dual
-- statement:
--   The Inv Different Arith construction uses the trace mul trace Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTraceSeparatingElement.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTraceSeparatingElement.lean#L112-L117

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

theorem GlobalTheory.InvDifferentArith.trace_mul_traceDual (a : 𝓞 E) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    Algebra.trace ℚ E ((a : E) * (integralBasis E).traceDual k) =
      (((RingOfIntegers.basis E).repr a k : ℤ) : ℚ) := by sorry
