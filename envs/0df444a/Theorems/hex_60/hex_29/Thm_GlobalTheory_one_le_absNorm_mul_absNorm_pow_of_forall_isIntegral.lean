-- Prove2me | Theorems.hex_60.hex_29.Thm_GlobalTheory_one_le_absNorm_mul_absNorm_pow_of_forall_isIntegral
-- name    : GlobalTheory.one_le_absNorm_mul_absNorm_pow_of_forall_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:14.018179+00:00
-- url     : https://prove2.me/theorems/60298508-8398-4cf6-ac5b-9eb10434daf0
-- title:
--   Global Theory: one le abs Norm mul abs Norm pow of forall is Integral
-- statement:
--   The Global Theory construction uses the one le abs Norm mul abs Norm pow of forall is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneLeNormMulPowIdeal.lean#L34-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneLeNormMulPowIdeal.lean#L34-L66

import Mathlib
import Definitions.hex_ad.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeNormMulPowIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Pointwise
open GlobalTheory

theorem GlobalTheory.one_le_absNorm_mul_absNorm_pow_of_forall_isIntegral :
    ∀ (K : Type) [Field K] [NumberField K] (I J : Submodule (𝓞 K) K) (hI : I.FG) (hJ : J.FG)
      (i : ℕ), I ≠ ⊥ → J ≠ ⊥ → (∀ y ∈ I, ∀ b ∈ J, IsIntegral ℤ (b ^ i * y)) →
      1 ≤ FractionalIdeal.absNorm
          (⟨I, FractionalIdeal.isFractional_of_fg hI⟩ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
        FractionalIdeal.absNorm
          (⟨J, FractionalIdeal.isFractional_of_fg hJ⟩ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ i := by sorry
