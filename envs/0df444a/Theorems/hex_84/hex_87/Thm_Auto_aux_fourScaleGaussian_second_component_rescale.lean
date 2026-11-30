-- Prove2me | Theorems.hex_84.hex_87.Thm_Auto_aux_fourScaleGaussian_second_component_rescale
-- name    : Auto.aux_fourScaleGaussian_second_component_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:02.914808+00:00
-- url     : https://prove2.me/theorems/848719d0-ffa2-547b-8c34-71581df942e4
-- title:
--   Auto: aux four Scale Gaussian second component rescale
-- statement:
--   Estimate the rescaled second Gaussian component.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15342-L15394
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15342-L15394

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

theorem Auto.aux_fourScaleGaussian_second_component_rescale (c : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (phiHat : ℝ → ℂ) (hc : 0 < c) (mu lambda t nu a : ℝ)
    (hmu : 0 < mu) (hmulambda : mu ≤ lambda) (hlambda : lambda ≤ 1 / 2)
    (ht : Real.sqrt 3 / 2 ≤ t) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (ha : 0 < a) :
    MemW0 (FourierTransformInv.fourierInv
      (fun xi : ℝ => secondGaussianMultiplier phiHat mu lambda t nu (a * xi))) ∧
      ∀ x : ℝ, ‖FourierTransformInv.fourierInv
        (fun xi : ℝ => secondGaussianMultiplier phiHat mu lambda t nu (a * xi)) x‖ ≤
        c * ((2 : ℝ) ^ N * max (C_secondGaussianEstimate 0)
          (C_secondGaussianEstimate N)) * scaledBracketBump N a x := by sorry
