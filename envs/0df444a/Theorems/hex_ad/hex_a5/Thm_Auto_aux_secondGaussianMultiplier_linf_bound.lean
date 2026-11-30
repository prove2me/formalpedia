-- Prove2me | Theorems.hex_ad.hex_a5.Thm_Auto_aux_secondGaussianMultiplier_linf_bound
-- name    : Auto.aux_secondGaussianMultiplier_linf_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:09:55.642656+00:00
-- url     : https://prove2.me/theorems/ada55655-1dfc-50e7-97e5-ed8bf8185ac8
-- title:
--   Auto: aux second Gaussian Multiplier linf bound
-- statement:
--   For `Auto.secondGaussianEstimate`, the Fourier-normalized L∞
--    derivative bound
--   obtained from the inverse-square tail.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13642-L13692
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13642-L13692

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_secondGaussianMultiplier_linf_bound (N : ℕ) (c : ℝ) (phiHat : ℝ → ℂ)
    (mu lambda t nu : ℝ) (hc : 0 ≤ c) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (ht : Real.sqrt 3 / 2 ≤ t)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ N *
      sSup (Set.range fun xi : ℝ =>
        ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤
      c * C_secondGaussianEstimate N := by sorry
