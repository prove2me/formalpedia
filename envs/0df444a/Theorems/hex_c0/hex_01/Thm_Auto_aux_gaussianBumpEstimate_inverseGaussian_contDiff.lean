-- Prove2me | Theorems.hex_c0.hex_01.Thm_Auto_aux_gaussianBumpEstimate_inverseGaussian_contDiff
-- name    : Auto.aux_gaussianBumpEstimate_inverseGaussian_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:45:28.41116+00:00
-- url     : https://prove2.me/theorems/c0010e2d-c91b-56f2-ba4c-e6cffa8610d7
-- title:
--   Auto: aux gaussian Bump Estimate inverse Gaussian cont Diff
-- statement:
--   For `Auto.gaussianBumpEstimate`, the reciprocal Gaussian is
--    smooth.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10645-L10651
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10645-L10651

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

theorem Auto.aux_gaussianBumpEstimate_inverseGaussian_contDiff (n : ℕ) :
    ContDiff ℝ (n + 1) (fun x : ℝ => (Auto.gaussian x)⁻¹) := by sorry
