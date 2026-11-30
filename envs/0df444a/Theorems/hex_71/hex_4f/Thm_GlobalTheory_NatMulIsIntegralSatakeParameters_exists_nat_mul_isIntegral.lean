-- Prove2me | Theorems.hex_71.hex_4f.Thm_GlobalTheory_NatMulIsIntegralSatakeParameters_exists_nat_mul_isIntegral
-- name    : GlobalTheory.NatMulIsIntegralSatakeParameters.exists_nat_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:23:18.53045+00:00
-- url     : https://prove2.me/theorems/714fbde1-b115-47a8-8238-1cf3dc83acd5
-- title:
--   Nat Mul Is Integral Satake Parameters: exists nat mul is Integral
-- statement:
--   The Nat Mul Is Integral Satake Parameters construction uses the exists nat mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ImportsFurther.lean#L5-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ImportsFurther.lean#L5-L15

import Mathlib
import Definitions.hex_dc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsFurther
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatMulIsIntegralSatakeParameters

theorem GlobalTheory.NatMulIsIntegralSatakeParameters.exists_nat_mul_isIntegral {E : Type} [Field E] [NumberField E] (a : E) :
    ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m : E) * a) := by sorry
