-- Prove2me | Theorems.hex_9d.hex_01.Thm_Auto_aux_fourScaleGaussian_rescaledSmoothDecay2
-- name    : Auto.aux_fourScaleGaussian_rescaledSmoothDecay2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:59.026101+00:00
-- url     : https://prove2.me/theorems/9d013c2e-0175-4141-9538-4a019402ded6
-- title:
--   Auto: aux four Scale Gaussian rescaled Smooth Decay2
-- statement:
--   A rescaled `smoothDecay2` estimate with the support-volume factor specialized to `[-1, 1]`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14839-L14936
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14839-L14936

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

theorem Auto.aux_fourScaleGaussian_rescaledSmoothDecay2 (N : ℕ) (hN : 2 ≤ N) (q : ℝ → ℂ)
    (hq : ContDiff ℝ N q) (hsupp : tsupport q ⊆ Set.Icc (-1 : ℝ) 1)
    (A B a : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hzero : ∀ xi : ℝ, ‖q xi‖ ≤ A)
    (hNth : ∀ xi : ℝ, ((2 * Real.pi)⁻¹ : ℝ) ^ N * ‖iteratedDeriv N q xi‖ ≤ B)
    (ha : 0 < a) :
    MemW0 (FourierTransformInv.fourierInv (fun xi : ℝ => q (a * xi))) ∧
      ∀ x : ℝ, ‖FourierTransformInv.fourierInv (fun xi : ℝ => q (a * xi)) x‖ ≤
        2 * C_smoothDecay2 N * max A B * scaledBracketBump N a x := by sorry
