-- Prove2me | Theorems.hex_67.hex_16.Thm_GlobalTheory_CompanionTheory_Metric_Telescope_fin_iic_telescope
-- name    : GlobalTheory.CompanionTheory.Metric.Telescope.fin_iic_telescope
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:39.727208+00:00
-- url     : https://prove2.me/theorems/6716a04c-482c-4e17-b827-b68913abd8d5
-- title:
--   Telescope: fin iic telescope
-- statement:
--   The Telescope construction uses the fin iic telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EqNegSumIicDifferences.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/EqNegSumIicDifferences.lean#L7-L33

import Mathlib
import Definitions.hex_0a.hex_29.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqNegSumIicDifferences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric GlobalTheory.CompanionTheory.Metric.Telescope

theorem GlobalTheory.CompanionTheory.Metric.Telescope.fin_iic_telescope : ∀ (N : ℕ) (M : Type) [AddCommGroup M] (f : Fin N → M) (i : Fin N),
    f i = -∑ k ∈ Finset.Iic i, (if h : (k : ℕ) = 0 then -f k else
      f ⟨(k : ℕ) - 1, by have := k.2; omega⟩ - f k) := by sorry
