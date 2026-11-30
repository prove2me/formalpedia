-- Prove2me | Theorems.hex_cc.hex_36.Thm_Auto_aux_gaussianBumpDecomposition_phiDifference_compactSupport
-- name    : Auto.aux_gaussianBumpDecomposition_phiDifference_compactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:51:40.165465+00:00
-- url     : https://prove2.me/theorems/cc364a52-66b9-5d7c-9487-9f4d3dff7cfe
-- title:
--   Auto: aux gaussian Bump Decomposition phi Difference compact Support
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the Fourier-side difference has compact support.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14501-L14509
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14501-L14509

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

theorem Auto.aux_gaussianBumpDecomposition_phiDifference_compactSupport (phiHat : ℝ → ℂ)
    {lambdaMinus lambdaPlus : ℝ} (hlambdaMinus : 0 < lambdaMinus)
    (hlambdaPlus : 0 < lambdaPlus) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) :
    HasCompactSupport (fun xi : ℝ => phiHat (lambdaMinus * xi) - phiHat (lambdaPlus * xi)) := by sorry
