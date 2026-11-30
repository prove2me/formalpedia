-- Prove2me | Theorems.hex_d9.hex_52.Thm_Auto_aux_gaussianBumpEstimate_complexInverseGaussian_contDiff_at
-- name    : Auto.aux_gaussianBumpEstimate_complexInverseGaussian_contDiff_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:58:25.397364+00:00
-- url     : https://prove2.me/theorems/d9529267-ee4c-5ac6-bf8c-0a15a9e68340
-- title:
--   Auto: aux gaussian Bump Estimate complex Inverse Gaussian cont Diff at
-- statement:
--   For `Auto.gaussianBumpEstimate`, the complex reciprocal
--    Gaussian has the required
--   finite smoothness.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10667-L10669
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10667-L10669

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

theorem Auto.aux_gaussianBumpEstimate_complexInverseGaussian_contDiff_at (n : ℕ) :
    ContDiff ℝ n (fun x : ℝ => (((Auto.gaussian x)⁻¹ : ℝ) : ℂ)) := by sorry
