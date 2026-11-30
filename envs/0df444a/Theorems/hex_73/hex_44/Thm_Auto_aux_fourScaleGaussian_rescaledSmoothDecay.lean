-- Prove2me | Theorems.hex_73.hex_44.Thm_Auto_aux_fourScaleGaussian_rescaledSmoothDecay
-- name    : Auto.aux_fourScaleGaussian_rescaledSmoothDecay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:42.356515+00:00
-- url     : https://prove2.me/theorems/7344d81d-8d88-5dad-80a7-48fbade49fd5
-- title:
--   Auto: aux four Scale Gaussian rescaled Smooth Decay
-- statement:
--   A rescaled `smoothDecay` estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14939-L15027
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14939-L15027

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

theorem Auto.aux_fourScaleGaussian_rescaledSmoothDecay (N : ℕ) (hN : 2 ≤ N) (r : ℝ → ℂ)
    (hr : ContDiff ℝ N r) (hrcompact : HasCompactSupport r)
    (A B a : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hzero : (∫ xi : ℝ, ‖r xi‖) ≤ A)
    (hNth : ((2 * Real.pi)⁻¹ : ℝ) ^ N *
      (∫ xi : ℝ, ‖iteratedDeriv N r xi‖) ≤ B)
    (ha : 0 < a) :
    MemW0 (FourierTransformInv.fourierInv (fun xi : ℝ => r (a * xi))) ∧
      ∀ x : ℝ, ‖FourierTransformInv.fourierInv (fun xi : ℝ => r (a * xi)) x‖ ≤
        (2 : ℝ) ^ N * max A B * scaledBracketBump N a x := by sorry
