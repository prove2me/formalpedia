-- Prove2me | Theorems.hex_5e.hex_dd.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_diffOp_pdT_le
-- name    : GroundTheory.Automorphic.Sobolev.sqrt_sum_diffOp_pdT_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:28.065372+00:00
-- url     : https://prove2.me/theorems/5edd9f1d-983c-4339-8f2a-59d2da8ef63a
-- title:
--   Sobolev: sqrt sum diff Op pd T le
-- statement:
--   The Sobolev construction uses the sqrt sum diff Op pd T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L214-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L214-L246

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

theorem GroundTheory.Automorphic.Sobolev.sqrt_sum_diffOp_pdT_le {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ} (ha : ∀ α ∈ A, ContDiff ℝ ∞ (a α))
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hPu : ∀ x ∈ U, diffOp A a u x = 0)
    {Ca Ma : ℝ} (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma)
    (hcoef : ∀ α ∈ A, ∀ x ∈ U, ∀ i, hsD i (a α) x ≤ Ca * Ma ^ i * i.factorial)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    Real.sqrt (∑ I : Fin k → Fin n, ‖diffOp A a (pdT I u) x‖ ^ 2) ≤
      ∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) * hsD (mabs α + ij.2) u x := by sorry
