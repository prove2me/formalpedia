-- Prove2me | Theorems.hex_d4.hex_0c.Thm_GlobalTheory_laurentSeries_eq_sum_single_mul_pow
-- name    : GlobalTheory.laurentSeries_eq_sum_single_mul_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:32:28.438387+00:00
-- url     : https://prove2.me/theorems/d40c9942-7e9b-5d5d-84b4-82810af18ce3
-- title:
--   Global Theory: laurent Series eq sum single mul pow
-- statement:
--   The Global Theory construction uses the laurent Series eq sum single mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesEqSumSingleMulPow.lean#L40-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesEqSumSingleMulPow.lean#L40-L69

import Mathlib
import Definitions.hex_9e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesEqSumSingleMulPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
open GlobalTheory

theorem GlobalTheory.laurentSeries_eq_sum_single_mul_pow :
    ∀ (p : ℕ) [Fact p.Prime] (f : LaurentSeries (ZMod p)), ∃ g : Fin p → LaurentSeries (ZMod p),
      f = ∑ j : Fin p, HahnSeries.single ((j : ℕ) : ℤ) (1 : ZMod p) * g j ^ p := by sorry
