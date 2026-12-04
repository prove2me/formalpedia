-- Prove2me | Theorems.hex_9d.hex_8c.Thm_GlobalTheory_PSer_exists_coef_hasSum_lam
-- name    : GlobalTheory.PSer.exists_coef_hasSum_lam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:49.648468+00:00
-- url     : https://prove2.me/theorems/9d8cf642-f6d8-5d17-95c8-a0413daa86c4
-- title:
--   PSer: exists coef has Sum lam
-- statement:
--   The PSer construction uses the exists coef has Sum lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoeffHasSumUntiltFrobeniusCombination.lean#L51-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoeffHasSumUntiltFrobeniusCombination.lean#L51-L109

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_10.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobeniusStatement
import Definitions.hex_a2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffHasSumUntiltFrobeniusCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.exists_coef_hasSum_lam : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (μ : Fin h → ℂ_[l]), 1 ≤ h → μ ≠ 0 →
    ∃ m : ℤ → ℂ_[l], (∀ k, m k = (l : ℂ_[l]) * m (k + h)) ∧ (∃ k, m k ≠ 0) ∧
      ∀ x : Fl l, ‖sh x‖ < 1 →
        HasSum (fun k : ℤ => m k * sh (pw k x)) (∑ i : Fin h, μ i * lam h i x) := by sorry
