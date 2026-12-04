-- Prove2me | Theorems.hex_62.hex_68.Thm_GroundTheory_Automorphic_Sobolev_wN_step
-- name    : GroundTheory.Automorphic.Sobolev.wN_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:12:55.241784+00:00
-- url     : https://prove2.me/theorems/6268e506-daa2-42cc-81ca-ea0d06235db9
-- title:
--   Sobolev: w N step
-- statement:
--   The Sobolev construction uses the w N step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L402-L565
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L402-L565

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

theorem GroundTheory.Automorphic.Sobolev.wN_step {m : ℕ} (hm : 1 ≤ m) {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ} (ha : ∀ α ∈ A, ContDiff ℝ ∞ (a α))
    {A₀ : ℝ} (hA₀0 : 0 ≤ A₀) (hA₀ : ∀ α ∈ A, ∀ x, ‖a α x‖ ≤ A₀) (hA : ∀ α ∈ A, mabs α ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u) (hu_c : HasCompactSupport u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hPu : ∀ x ∈ U, diffOp A a u x = 0)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχU : tsupport χ ⊆ U)
    {Ca Ma : ℝ} (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma)
    (hcoef : ∀ α ∈ A, ∀ x ∈ U, ∀ i, hsD i (a α) x ≤ Ca * Ma ^ i * i.factorial)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hE : ∀ v : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ U → l2n (hsD m v) ≤
        C₀ * (l2n (fun x ↦ ‖diffOp A a v x‖) + ∑ j ∈ range m, l2n (hsD j v)))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ m → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i))
    (k : ℕ) :
    wN χ u (m + k) ≤
      C₀ * ((∑ α ∈ A, ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
            (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) * wN χ u (mabs α + ij.2)) +
          (∑ α ∈ A, A₀ * ∑ ij ∈ (antidiagonal (mabs α)).filter (fun ij ↦ 0 < ij.1),
            ((mabs α).choose ij.1 : ℝ) * (K * ((m + k : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k)) +
          ∑ j ∈ range m, ∑ ij ∈ antidiagonal j,
            (j.choose ij.1 : ℝ) * (K * ((m + k : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k)) +
      ∑ ij ∈ (antidiagonal m).filter (fun ij ↦ 0 < ij.1),
        (m.choose ij.1 : ℝ) * (K * ((m + k : ℕ) : ℝ) ^ ij.1) * wN χ u (ij.2 + k) := by sorry
