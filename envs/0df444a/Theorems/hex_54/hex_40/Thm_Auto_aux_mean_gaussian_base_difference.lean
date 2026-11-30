-- Prove2me | Theorems.hex_54.hex_40.Thm_Auto_aux_mean_gaussian_base_difference
-- name    : Auto.aux_mean_gaussian_base_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:31.577166+00:00
-- url     : https://prove2.me/theorems/5440f56d-0a5a-4ac6-b7ef-da333c7cde27
-- title:
--   Auto: aux mean gaussian base difference
-- statement:
--   The mean-value bump estimate for a normalized Gaussian-bump quotient.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15736-L15818
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15736-L15818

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

theorem Auto.aux_mean_gaussian_base_difference (N : ℕ) (hN : 2 ≤ N)
    (c beta : ℝ) (phiHat : ℝ → ℂ) (hc : 0 < c)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (x y : ℝ) :
    ‖FourierTransformInv.fourierInv (gaussianBumpQuotient beta phiHat) (x + y) -
        FourierTransformInv.fourierInv (gaussianBumpQuotient beta phiHat) x‖ ≤
      C_meanValueBumpEstimate N *
        (c * aux_maxUpTo C_gaussianBumpEstimate N) *
        min 1 (2 * Real.pi * |y|) *
        (bracketBump (x + y) ^ N + bracketBump x ^ N) := by sorry
