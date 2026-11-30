-- Prove2me | Theorems.hex_9e.hex_e5.Thm_GlobalTheory_powerSeries_eq_sum_X_pow_mul_pow
-- name    : GlobalTheory.powerSeries_eq_sum_X_pow_mul_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:35.744191+00:00
-- url     : https://prove2.me/theorems/9ee5001e-268a-4ae2-84b0-6a4e5006226b
-- title:
--   Global Theory: power Series eq sum X pow mul pow
-- statement:
--   The Global Theory construction uses the power Series eq sum X pow mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesEqSumSingleMulPow.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesEqSumSingleMulPow.lean#L12-L38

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

theorem GlobalTheory.powerSeries_eq_sum_X_pow_mul_pow (p : ℕ) [hp : Fact p.Prime] (F : PowerSeries (ZMod p)) :
    ∃ G : Fin p → PowerSeries (ZMod p),
      F = ∑ j : Fin p, PowerSeries.X ^ (j : ℕ) * G j ^ p := by sorry
