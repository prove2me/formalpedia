-- Prove2me | Theorems.hex_66.hex_b6.Thm_GlobalTheory_PowerScaledNormBound_exists_pow_mul_norm_le_one
-- name    : GlobalTheory.PowerScaledNormBound.exists_pow_mul_norm_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:11:42.312884+00:00
-- url     : https://prove2.me/theorems/66b6090d-3f0b-4fd2-9b1d-0b217f004b41
-- title:
--   Power Scaled Norm Bound: exists pow mul norm le one
-- statement:
--   The Power Scaled Norm Bound construction uses the exists pow mul norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulNormLeOne.lean#L5-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulNormLeOne.lean#L5-L19

import Mathlib
import Definitions.hex_8e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerScaledNormBound

theorem GlobalTheory.PowerScaledNormBound.exists_pow_mul_norm_le_one (p : ℕ) [Fact (Nat.Prime p)] (y : PadicAlgCl p) :
    ∃ k : ℕ, ‖(p : PadicAlgCl p) ^ k * y‖ ≤ (1 : ℝ) := by sorry
