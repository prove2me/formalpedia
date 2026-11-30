-- Prove2me | Theorems.hex_a0.hex_65.Thm_GroundTheory_Automorphic_Sobolev_exists_coef_bound
-- name    : GroundTheory.Automorphic.Sobolev.exists_coef_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:51:48.864907+00:00
-- url     : https://prove2.me/theorems/a06590a6-faeb-4371-a73f-927ac39e1327
-- title:
--   Sobolev: exists coef bound
-- statement:
--   The Sobolev construction uses the exists coef bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoelliptic.lean#L186-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoelliptic.lean#L186-L206

import Mathlib
import Definitions.hex_1e.hex_cb.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoSeries
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.exists_coef_bound {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ α ∈ A, AnalyticAt ℝ (a α) x₀) :
    ∃ ρ > 0, ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ α ∈ A, ∀ y ∈ Metric.ball x₀ ρ, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (a α) y‖ ≤ C * M ^ k * k.factorial := by sorry
