-- Prove2me | Theorems.hex_4d.hex_d0.Thm_Auto_aux_gaussianEstimate_inverseGaussian
-- name    : Auto.aux_gaussianEstimate_inverseGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:45:16.58613+00:00
-- url     : https://prove2.me/theorems/4dd01497-32d2-5be7-89e8-ac09dec68999
-- title:
--   Auto: aux gaussian Estimate inverse Gaussian
-- statement:
--   For `Auto.gaussianEstimate`, this rewrites the reciprocal
--    Gaussian in a form whose
--   derivatives are explicit.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10489-L10494
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10489-L10494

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

theorem Auto.aux_gaussianEstimate_inverseGaussian (x : ℝ) :
    (Auto.gaussian x)⁻¹ = Real.exp (Real.pi * x ^ 2) := by sorry
