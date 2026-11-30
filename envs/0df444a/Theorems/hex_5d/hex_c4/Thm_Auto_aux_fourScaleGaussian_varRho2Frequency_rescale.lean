-- Prove2me | Theorems.hex_5d.hex_c4.Thm_Auto_aux_fourScaleGaussian_varRho2Frequency_rescale
-- name    : Auto.aux_fourScaleGaussian_varRho2Frequency_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:01.531562+00:00
-- url     : https://prove2.me/theorems/5dc45e18-4a56-4780-9122-dbb76f0648b3
-- title:
--   Auto: aux four Scale Gaussian var Rho2 Frequency rescale
-- statement:
--   The remainder multiplier is the normalized second Gaussian multiplier.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15122-L15142
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15122-L15142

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

theorem Auto.aux_fourScaleGaussian_varRho2Frequency_rescale (phiHat : ℝ → ℂ)
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ) (hlambdaPlus : lambdaPlus ≠ 0) :
    (fun xi : ℝ => secondGaussianMultiplier phiHat
      (muMinus * Real.sqrt |nu| / lambdaPlus) (lambdaMinus / lambdaPlus)
      (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) / lambdaPlus) nu (lambdaPlus * xi)) =
      fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu := by sorry
