-- Prove2me | Theorems.hex_5c.hex_0b.Thm_GroundTheory_Automorphic_Sobolev_weight_hsD_add_le
-- name    : GroundTheory.Automorphic.Sobolev.weight_hsD_add_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:12:12.352108+00:00
-- url     : https://prove2.me/theorems/5c0b30dc-c1b9-5974-987b-d49ba45e0ec0
-- title:
--   Sobolev: weight hs D add le
-- statement:
--   The Sobolev construction uses the weight hs D add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L133-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L133-L191

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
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

theorem GroundTheory.Automorphic.Sobolev.weight_hsD_add_le {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {K : ℝ} (hK0 : 0 ≤ K) {L₀ : ℕ}
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ L₀ → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i))
    {k s m : ℕ} (hmL : m ≤ L₀) (hms : m + k ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
    χ x ^ s * hsD (m + k) u x ≤
      Real.sqrt (∑ I : Fin k → Fin n, hsD m (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x ^ 2) +
      ∑ ij ∈ (antidiagonal m).filter (fun ij ↦ 0 < ij.1), (m.choose ij.1 : ℝ) *
        (K * (s : ℝ) ^ ij.1) * (χ x ^ (ij.2 + k) * hsD (ij.2 + k) u x) := by sorry
