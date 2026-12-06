-- Prove2me | Theorems.hex_a1.hex_87.Thm_GlobalTheory_InvDifferentArith_base
-- name    : GlobalTheory.InvDifferentArith.base
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:57:11.104996+00:00
-- url     : https://prove2.me/theorems/a1876445-5e6d-5cae-9a7e-6b0f5d2d4b73
-- title:
--   Inv Different Arith: base
-- statement:
--   The Inv Different Arith construction uses the base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTraceSeparatingElement.lean#L119-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentTraceSeparatingElement.lean#L119-L178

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

theorem GlobalTheory.InvDifferentArith.base {O : Type} [CommRing O] [Algebra O C] {v : Valuation C ℝ≥0} (hv : v.Integers O)
    (φ₀ : E →+* C) :
    ∃ δ : C, δ ≠ 0 ∧ (∃ (n : ℕ) (r : Fin n → O) (a : Fin n → 𝓞 E), ∀ σ : E →+* C,
      ∑ k, algebraMap O C (r k) * σ (a k) = if σ = φ₀ then δ else 0) ∧
    ∀ (n : ℕ) (r : Fin n → O) (a : Fin n → 𝓞 E) (s : C), (∀ σ : E →+* C,
      ∑ k, algebraMap O C (r k) * σ (a k) = if σ = φ₀ then s else 0) → v s ≤ v δ := by sorry
