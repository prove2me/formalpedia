-- Prove2me | Theorems.hex_5e.hex_a1.Thm_Auto_aux_gaussianBumpDecomposition_phiDifference_eventuallyEq_zero
-- name    : Auto.aux_gaussianBumpDecomposition_phiDifference_eventuallyEq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:51:26.016284+00:00
-- url     : https://prove2.me/theorems/5ea1994e-73ef-51d9-a536-a3d90dd859ac
-- title:
--   Auto: aux gaussian Bump Decomposition phi Difference eventually Eq zero
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the plateau cancels the scaled Fourier
--   difference near zero.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14275-L14291
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14275-L14291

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

theorem Auto.aux_gaussianBumpDecomposition_phiDifference_eventuallyEq_zero (phiHat : ℝ → ℂ)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    (a b : ℝ) :
    (fun xi : ℝ => phiHat (a * xi) - phiHat (b * xi)) =ᶠ[nhds 0] 0 := by sorry
