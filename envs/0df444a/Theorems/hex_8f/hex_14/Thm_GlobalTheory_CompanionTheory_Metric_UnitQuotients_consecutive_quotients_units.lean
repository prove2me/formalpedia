-- Prove2me | Theorems.hex_8f.hex_14.Thm_GlobalTheory_CompanionTheory_Metric_UnitQuotients_consecutive_quotients_units
-- name    : GlobalTheory.CompanionTheory.Metric.UnitQuotients.consecutive_quotients_units
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:26.448082+00:00
-- url     : https://prove2.me/theorems/8f1411f1-a824-4c4e-8b59-00ad40c97bba
-- title:
--   Unit Quotients: consecutive quotients units
-- statement:
--   The Unit Quotients construction uses the consecutive quotients units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RatioSuccessiveNonzeroRegular.lean#L7-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RatioSuccessiveNonzeroRegular.lean#L7-L62

import Mathlib
import Definitions.hex_8e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RatioSuccessiveNonzeroRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric GlobalTheory.CompanionTheory.Metric.UnitQuotients

theorem GlobalTheory.CompanionTheory.Metric.UnitQuotients.consecutive_quotients_units :
    ∀ (Φ : Type) [Field Φ] (R : Subring Φ) (N : ℕ) (G E : Fin N → Φ), (∀ i, E i ≠ 0) → (∀ i, (∏ k ∈ Finset.Iic i, G k) / E i ≠ 0 ∧ (∏ k ∈ Finset.Iic i, G k) / E i ∈ R ∧ ((∏ k ∈ Finset.Iic i, G k) / E i)⁻¹ ∈ R) → ∀ i : Fin N, G i / (if h : (i : ℕ) = 0 then E i else E i / E ⟨(i : ℕ) - 1, by have := i.2; omega⟩) ≠ 0 ∧ G i / (if h : (i : ℕ) = 0 then E i else E i / E ⟨(i : ℕ) - 1, by have := i.2; omega⟩) ∈ R ∧ (G i / (if h : (i : ℕ) = 0 then E i else E i / E ⟨(i : ℕ) - 1, by have := i.2; omega⟩))⁻¹ ∈ R := by sorry
