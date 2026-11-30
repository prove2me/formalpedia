-- Prove2me | Theorems.hex_aa.hex_a4.Thm_GlobalTheory_mul_pow_le_one_of_forall_isIntegral
-- name    : GlobalTheory.mul_pow_le_one_of_forall_isIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:38:01.271499+00:00
-- url     : https://prove2.me/theorems/aaa406ed-0f18-58a0-a5b9-be214e4af601
-- title:
--   Global Theory: mul pow le one of forall is Integral
-- statement:
--   The Global Theory construction uses the mul pow le one of forall is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneLeNormMulPowIdeal.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneLeNormMulPowIdeal.lean#L8-L32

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

theorem GlobalTheory.mul_pow_le_one_of_forall_isIntegral {K : Type} [Field K] [NumberField K]
    (I J : Submodule (𝓞 K) K) (i : ℕ) (h : ∀ y ∈ I, ∀ b ∈ J, IsIntegral ℤ (b ^ i * y)) :
    I * J ^ i ≤ 1 := by sorry
