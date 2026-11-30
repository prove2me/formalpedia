-- Prove2me | Theorems.hex_59.hex_c8.Thm_GlobalTheory_T_laurentSeries_eq_sum_single_mul_pow_prime
-- name    : GlobalTheory.T.laurentSeries_eq_sum_single_mul_pow_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:29:56.084987+00:00
-- url     : https://prove2.me/theorems/59c839f8-99a1-501e-b70d-e5e7fb66aade
-- title:
--   T: laurent Series eq sum single mul pow prime
-- statement:
--   The T construction uses the laurent Series eq sum single mul pow prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesEqSumSingleMulPowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesEqSumSingleMulPowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesEqSumSingleMulPow
import Mathlib
import Definitions.hex_6d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesEqSumSingleMulPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.laurentSeries_eq_sum_single_mul_pow_prime : ∀ (p : ℕ) [Fact p.Prime] (f : LaurentSeries (ZMod p)), ∃ g : Fin p → LaurentSeries (ZMod p), f = ∑ j : Fin p, HahnSeries.single ((j : ℕ) : ℤ) (1 : ZMod p) * g j ^ p := by sorry
