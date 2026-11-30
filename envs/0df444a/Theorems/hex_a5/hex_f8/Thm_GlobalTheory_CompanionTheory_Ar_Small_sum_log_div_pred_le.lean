-- Prove2me | Theorems.hex_a5.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Small_sum_log_div_pred_le
-- name    : GlobalTheory.CompanionTheory.Ar.Small.sum_log_div_pred_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:14:31.374797+00:00
-- url     : https://prove2.me/theorems/a5f8b573-2c80-4341-938b-cc8118532310
-- title:
--   Small: sum log div pred le
-- statement:
--   The Small construction uses the sum log div pred le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogDivPredLe.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogDivPredLe.lean#L7-L37

import Mathlib
import Definitions.hex_19.hex_26.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumPrimeLogDivLeStatement
import Definitions.hex_34.hex_49.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogDivNSqLeTwoStatement
import Definitions.hex_de.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogDivPredLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small

theorem GlobalTheory.CompanionTheory.Ar.Small.sum_log_div_pred_le :
    ∀ (x : ℝ) (S : Finset ℕ), 1 ≤ x → (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ x) →
      ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) ≤ Real.log x + 17 / 5 := by sorry
