-- Prove2me | Theorems.hex_71.hex_6f.Thm_Auto_aux_phiJ_profile_to_schwartz
-- name    : Auto.aux_phiJ_profile_to_schwartz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:49:22.43613+00:00
-- url     : https://prove2.me/theorems/716f22db-2fc3-503a-908f-e9b53594c6f0
-- title:
--   Auto: aux phi J profile to schwartz
-- statement:
--   The Auto construction uses the aux phi J profile to schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2150-L2193
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2150-L2193

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_phiJ_profile_to_schwartz
    (theta p q : ℝ → ℝ) (thetaC pC : ℝ → ℂ) (K : Set ℝ) (C : ℝ)
    (hqdef : ∀ x, q x = √(2 * theta x ^ 2 - p x))
    (hrad : ∀ x, 0 ≤ 2 * theta x ^ 2 - p x)
    (hqcompact : HasCompactSupport q)
    (hqsmooth : ContDiff ℝ (⊤ : ℕ∞) q)
    (hqeven : ∀ x, q (-x) = q x)
    (hqsupport : Function.support q ⊆ K)
    (hqderiv : ∀ m : ℕ, m < 3 → ∀ x, |iteratedDeriv m q x| ≤ C)
    (hthetaC : ∀ x, thetaC x = (theta x : ℂ))
    (hpC : ∀ x, pC x = (p x : ℂ)) :
    ∃ psi : SchwartzMap ℝ ℝ,
      (∀ x : ℝ,
        FourierTransform.fourier (fun y : ℝ => (psi y : ℂ)) x ^ 2 =
          2 * thetaC x ^ 2 - pC x) ∧
      (∀ x : ℝ, psi (-x) = psi x) ∧
      Function.support (FourierTransform.fourier (fun y : ℝ => (psi y : ℂ))) ⊆ K ∧
      (∀ m : ℕ, m < 3 → ∀ x : ℝ,
        ‖iteratedDeriv m
          (FourierTransform.fourier (fun y : ℝ => (psi y : ℂ))) x‖ ≤ C) := by sorry
