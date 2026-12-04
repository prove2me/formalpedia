-- Prove2me | Theorems.hex_6a.hex_e1.Thm_GlobalTheory_PSer_sum_mul_Lam_eq_zero
-- name    : GlobalTheory.PSer.sum_mul_Lam_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:21:33.653558+00:00
-- url     : https://prove2.me/theorems/6ae18c9b-4cc4-5f69-903f-07d525724796
-- title:
--   PSer: sum mul Lam eq zero
-- statement:
--   The PSer construction uses the sum mul Lam eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumMulUntiltFrobeniusDoubleSeriesEqZero.lean#L27-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumMulUntiltFrobeniusDoubleSeriesEqZero.lean#L27-L46

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
import Definitions.hex_85.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulUntiltFrobeniusDoubleSeriesEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.Per GlobalTheory.PSer Filter Topology
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.sum_mul_Lam_eq_zero : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (μ : Fin h → ℂ_[l]) (i : ℕ) (y : ℕ → Fin h → Fl l) (ρ : ℝ),
    1 ≤ h → ρ < 1 → (∀ k j, ‖sh (y k j)‖ ≤ ρ) →
    HasSum (fun k : ℕ => (l : ℂ_[l]) ^ k * ∑ j, μ j * lam h i (y k j)) 0 →
    ∑ j, μ j * abelian₂ h i (fun k => y k j) = 0 := by sorry
