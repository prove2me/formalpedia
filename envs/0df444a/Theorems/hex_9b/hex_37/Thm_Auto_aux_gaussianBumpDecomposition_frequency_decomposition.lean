-- Prove2me | Theorems.hex_9b.hex_37.Thm_Auto_aux_gaussianBumpDecomposition_frequency_decomposition
-- name    : Auto.aux_gaussianBumpDecomposition_frequency_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:51.518152+00:00
-- url     : https://prove2.me/theorems/9b376472-fc09-4ebd-9b8e-66c40376f9db
-- title:
--   Auto: aux gaussian Bump Decomposition frequency decomposition
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the three frequency components sum to the
--   defining multiplier.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14636-L14675
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14636-L14675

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

theorem Auto.aux_gaussianBumpDecomposition_frequency_decomposition (phiHat : ℝ → ℂ)
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ muPlus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu =
      fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu +
        fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu +
          fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu := by sorry
