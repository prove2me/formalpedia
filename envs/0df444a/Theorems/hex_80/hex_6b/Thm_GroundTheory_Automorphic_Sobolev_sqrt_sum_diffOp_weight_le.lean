-- Prove2me | Theorems.hex_80.hex_6b.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_diffOp_weight_le
-- name    : GroundTheory.Automorphic.Sobolev.sqrt_sum_diffOp_weight_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:17.695438+00:00
-- url     : https://prove2.me/theorems/806b2cf4-233c-487d-afdb-90ba8ef67930
-- title:
--   Sobolev: sqrt sum diff Op weight le
-- statement:
--   The Sobolev construction uses the sqrt sum diff Op weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L248-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L248-L369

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

theorem GroundTheory.Automorphic.Sobolev.sqrt_sum_diffOp_weight_le {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ} (ha : ∀ α ∈ A, ContDiff ℝ ∞ (a α))
    {A₀ : ℝ} (hA₀0 : 0 ≤ A₀) (hA₀ : ∀ α ∈ A, ∀ x, ‖a α x‖ ≤ A₀) {m : ℕ}
    (hA : ∀ α ∈ A, mabs α ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hPu : ∀ x ∈ U, diffOp A a u x = 0)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχU : ∀ x, x ∉ U → χ x = 0)
    {Ca Ma : ℝ} (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma)
    (hcoef : ∀ α ∈ A, ∀ x ∈ U, ∀ i, hsD i (a α) x ≤ Ca * Ma ^ i * i.factorial)
    {K : ℝ} (hK0 : 0 ≤ K) {L₀ : ℕ}
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ L₀ → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i))
    (hmL : m ≤ L₀) {k s : ℕ} (hs : s = k + m) (hs1 : 1 ≤ s) (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (∑ I : Fin k → Fin n,
        ‖diffOp A a (fun y ↦ ((χ y : ℂ)) ^ s * pdT I u y) x‖ ^ 2) ≤
      ∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
          (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) *
            (χ x ^ (mabs α + ij.2) * hsD (mabs α + ij.2) u x) +
        ∑ α ∈ A, A₀ * ∑ ij ∈ (antidiagonal (mabs α)).filter (fun ij ↦ 0 < ij.1),
          ((mabs α).choose ij.1 : ℝ) * (K * (s : ℝ) ^ ij.1) *
            (χ x ^ (ij.2 + k) * hsD (ij.2 + k) u x) := by sorry
