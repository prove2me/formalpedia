-- Prove2me | Theorems.hex_73.hex_9d.Thm_GroundTheory_Automorphic_Sobolev_hsD_le_of_sobolev
-- name    : GroundTheory.Automorphic.Sobolev.hsD_le_of_sobolev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:46:07.928793+00:00
-- url     : https://prove2.me/theorems/739de8d6-79a3-40bc-bc51-8bbfa345c5b6
-- title:
--   Sobolev: hs D le of sobolev
-- statement:
--   The Sobolev construction uses the hs D le of sobolev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoelliptic.lean#L68-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoelliptic.lean#L68-L124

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

theorem GroundTheory.Automorphic.Sobolev.hsD_le_of_sobolev {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u)
    (hu_c : HasCompactSupport u) {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {K : ℝ} (hK0 : 0 ≤ K) {L₀ : ℕ}
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ L₀ → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i))
    {σ : ℕ} (hσL : σ ≤ L₀) {CS : ℝ} (hCS : 0 ≤ CS)
    (hsob : ∀ w : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ x, ‖w x‖ ≤ CS * (l2n (hsD 0 w) + l2n (hsD σ w)))
    (k : ℕ) {y : EuclideanSpace ℝ (Fin n)} (hy : χ y = 1) :
    hsD k u y ≤ CS * ((∑ ij ∈ antidiagonal 0, (Nat.choose 0 ij.1 : ℝ) *
        (K * ((k + σ : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k)) +
      ∑ ij ∈ antidiagonal σ, (σ.choose ij.1 : ℝ) * (K * ((k + σ : ℕ) : ℝ) ^ ij.1) *
        wN χ u (ij.2 + k)) := by sorry
