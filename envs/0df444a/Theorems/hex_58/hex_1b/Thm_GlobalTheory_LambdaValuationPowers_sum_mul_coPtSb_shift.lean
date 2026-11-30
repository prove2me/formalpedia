-- Prove2me | Theorems.hex_58.hex_1b.Thm_GlobalTheory_LambdaValuationPowers_sum_mul_coPtSb_shift
-- name    : GlobalTheory.LambdaValuationPowers.sum_mul_coPtSb_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:57:04.449897+00:00
-- url     : https://prove2.me/theorems/581b83b3-9819-5cf0-8799-d4305a167372
-- title:
--   Lambda Valuation Powers: sum mul co Pt Sb shift
-- statement:
--   The Lambda Valuation Powers construction uses the sum mul co Pt Sb shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SumMulCoPtSbEqSumInv.lean#L87-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SumMulCoPtSbEqSumInv.lean#L87-L107

import Mathlib
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_27.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SumMulCoPtSbEqSumInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K]

theorem GlobalTheory.LambdaValuationPowers.sum_mul_coPtSb_shift (N p m k : ℕ) [NeZero N] (ψ : DirichletCharacter K (p ^ m)) (χ : DirichletCharacter K N)
    (c d x : ℤ) (t : (ZMod N)ˣ) (s : ℕ) :
    ∑ δ : (ZMod N)ˣ, χ (δ : ZMod N) * coPtSb N p m k ψ c d (((t : ZMod N).val : ℤ) * (x * ((δ : ZMod N).val : ℤ)))
        (((t : ZMod N).val : ℤ) * ((δ : ZMod N).val : ℤ)) s =
      (χ (t : ZMod N))⁻¹ *
        ∑ δ : (ZMod N)ˣ, χ (δ : ZMod N) * coPtSb N p m k ψ c d (x * ((δ : ZMod N).val : ℤ)) ((δ : ZMod N).val : ℤ) s := by sorry
