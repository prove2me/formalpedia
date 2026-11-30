-- Prove2me | Theorems.hex_73.hex_84.Thm_Auto_aux_gaussianBumpEstimate_scaledInverseGaussian_iteratedDeriv
-- name    : Auto.aux_gaussianBumpEstimate_scaledInverseGaussian_iteratedDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:55.42602+00:00
-- url     : https://prove2.me/theorems/73845778-b026-4d7d-a412-b2641e6370c4
-- title:
--   Auto: aux gaussian Bump Estimate scaled Inverse Gaussian iterated Deriv
-- statement:
--   For `Auto.gaussianBumpEstimate`, this is the
--    iterated-derivative scaling rule for
--   the reciprocal Gaussian.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10676-L10687
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10676-L10687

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

theorem Auto.aux_gaussianBumpEstimate_scaledInverseGaussian_iteratedDeriv
    (n : ℕ) (mu xi : ℝ) :
    iteratedDeriv n (fun x : ℝ => (((Auto.gaussian (mu * x))⁻¹ : ℝ) : ℂ)) xi =
      mu ^ n •
        ((iteratedDeriv n (fun y : ℝ => (Auto.gaussian y)⁻¹) (mu * xi) : ℝ) : ℂ) := by sorry
