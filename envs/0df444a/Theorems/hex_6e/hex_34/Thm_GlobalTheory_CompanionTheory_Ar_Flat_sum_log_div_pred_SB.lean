-- Prove2me | Theorems.hex_6e.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Flat_sum_log_div_pred_SB
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.sum_log_div_pred_SB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:05:50.865866+00:00
-- url     : https://prove2.me/theorems/6e3483cb-53ad-4139-8f0d-77db3f483f14
-- title:
--   Flat: sum log div pred SB
-- statement:
--   The Flat construction uses the sum log div pred SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogPrimeDivPredBound.lean#L36-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/SumLogPrimeDivPredBound.lean#L36-L96

import Mathlib
import Definitions.hex_de.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogDivPredLe
import Definitions.hex_a6.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogPrimeDivPredBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.sum_log_div_pred_SB :
    ∀ (B : ℕ) (bad S : Finset ℕ), 128 ≤ B → bad.card ≤ B →
      (∀ p ∈ S, p.Prime ∧ (p ≤ B ∨ p ∈ bad)) →
      ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) ≤ 3 * Real.log B + 1 := by sorry
