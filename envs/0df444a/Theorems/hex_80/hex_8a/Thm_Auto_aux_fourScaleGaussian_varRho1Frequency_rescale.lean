-- Prove2me | Theorems.hex_80.hex_8a.Thm_Auto_aux_fourScaleGaussian_varRho1Frequency_rescale
-- name    : Auto.aux_fourScaleGaussian_varRho1Frequency_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:04.328546+00:00
-- url     : https://prove2.me/theorems/808a3c32-2e39-475c-a4e6-3c2ba9108684
-- title:
--   Auto: aux four Scale Gaussian var Rho1 Frequency rescale
-- statement:
--   The second multiplier is a negated rescaled Gaussian-bump quotient.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15090-L15102
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15090-L15102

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

theorem Auto.aux_fourScaleGaussian_varRho1Frequency_rescale (phiHat : ℝ → ℂ)
    (muMinus lambdaPlus nu : ℝ) (hlambdaPlus : lambdaPlus ≠ 0) :
    (fun xi : ℝ => -gaussianBumpQuotient
      (muMinus * Real.sqrt |nu| / lambdaPlus) phiHat (lambdaPlus * xi)) =
      fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu := by sorry
