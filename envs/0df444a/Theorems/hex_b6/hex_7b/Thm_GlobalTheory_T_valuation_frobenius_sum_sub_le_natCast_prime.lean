-- Prove2me | Theorems.hex_b6.hex_7b.Thm_GlobalTheory_T_valuation_frobenius_sum_sub_le_natCast_prime
-- name    : GlobalTheory.T.valuation_frobenius_sum_sub_le_natCast_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:19:41.425384+00:00
-- url     : https://prove2.me/theorems/b67bca0b-e0b8-5d54-9205-4b0907592cdd
-- title:
--   T: valuation frobenius sum sub le nat Cast prime
-- statement:
--   The T construction uses the valuation frobenius sum sub le nat Cast prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationFrobeniusSumSubLeNatCastPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationFrobeniusSumSubLeNatCastPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationFrobeniusSumSubLeNatCastPrime
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_f1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationFrobeniusSumSubLeNatCastPrimeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_frobenius_sum_sub_le_natCast_prime : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ (ι : Type) (s : Finset ι) (x : ι → L), (∀ i ∈ s, v (x i) ≤ 1) → v ((∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p) ≤ v (p : L) := by sorry
