-- Prove2me | Theorems.hex_ab.hex_50.Thm_Auto_aux_gaussianBumpDecomposition_varRho0Frequency_continuous
-- name    : Auto.aux_gaussianBumpDecomposition_varRho0Frequency_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:31.026862+00:00
-- url     : https://prove2.me/theorems/ab50b4f7-a208-4a8b-a6a0-0a326939a4b6
-- title:
--   Auto: aux gaussian Bump Decomposition var Rho0 Frequency continuous
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the first frequency component is continuous.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14407-L14414
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14407-L14414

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

theorem Auto.aux_gaussianBumpDecomposition_varRho0Frequency_continuous
    (phiHat : ℝ → ℂ) (hphi : Continuous phiHat) (muMinus lambdaMinus nu : ℝ) :
    Continuous (fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu) := by sorry
