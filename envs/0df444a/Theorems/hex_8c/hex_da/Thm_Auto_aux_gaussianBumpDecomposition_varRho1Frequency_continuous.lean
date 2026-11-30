-- Prove2me | Theorems.hex_8c.hex_da.Thm_Auto_aux_gaussianBumpDecomposition_varRho1Frequency_continuous
-- name    : Auto.aux_gaussianBumpDecomposition_varRho1Frequency_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:24.569772+00:00
-- url     : https://prove2.me/theorems/8cda84a0-66c3-438f-a357-16f9a7724f61
-- title:
--   Auto: aux gaussian Bump Decomposition var Rho1 Frequency continuous
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the second frequency component is continuous.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14417-L14424
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14417-L14424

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

theorem Auto.aux_gaussianBumpDecomposition_varRho1Frequency_continuous
    (phiHat : ℝ → ℂ) (hphi : Continuous phiHat) (muMinus lambdaPlus nu : ℝ) :
    Continuous (fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu) := by sorry
