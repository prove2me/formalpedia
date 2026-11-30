-- Prove2me | Theorems.hex_6d.hex_e7.Thm_GlobalTheory_T_length_quotient_span_pow_le_mul_length
-- name    : GlobalTheory.T.length_quotient_span_pow_le_mul_length
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:02:03.011972+00:00
-- url     : https://prove2.me/theorems/6de769f8-40b9-4aaa-abd5-c7f4a2c7c254
-- title:
--   T: length quotient span pow le mul length
-- statement:
--   The T construction uses the length quotient span pow le mul length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSpanPowLeMulLengthStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSpanPowLeMulLengthStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSpanPowLeMulLength
import Mathlib
import Definitions.hex_0e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSpanPowLeMulLengthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.length_quotient_span_pow_le_mul_length : ∀ (O : Type) [CommRing O] (p : O) (n : ℕ), Module.length O (O ⧸ Ideal.span {p ^ n}) ≤ (n : ℕ∞) * Module.length O (O ⧸ Ideal.span {p}) := by sorry
