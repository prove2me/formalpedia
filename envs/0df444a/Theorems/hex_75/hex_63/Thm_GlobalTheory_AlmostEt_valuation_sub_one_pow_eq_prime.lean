-- Prove2me | Theorems.hex_75.hex_63.Thm_GlobalTheory_AlmostEt_valuation_sub_one_pow_eq_prime
-- name    : GlobalTheory.AlmostEt.valuation_sub_one_pow_eq_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:10:54.401459+00:00
-- url     : https://prove2.me/theorems/75638320-c64f-414f-aa5c-2e397b1c4c06
-- title:
--   Almost Et: valuation sub one pow eq prime
-- statement:
--   The Almost Et construction uses the valuation sub one pow eq prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationSubOnePowEqPrime.lean#L19-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationSubOnePowEqPrime.lean#L19-L44

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_61.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubOnePowEqPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.valuation_sub_one_pow_eq_prime :
    ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ ζ : L,
      IsPrimitiveRoot ζ p → v (ζ - 1) ^ (p - 1) = v (p : L) := by sorry
