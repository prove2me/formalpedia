-- Prove2me | Theorems.hex_d0.hex_78.Thm_Auto_aux_gaussianBumpDecomposition_varRho2Frequency_continuous
-- name    : Auto.aux_gaussianBumpDecomposition_varRho2Frequency_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:11.104459+00:00
-- url     : https://prove2.me/theorems/d078bdf9-7e25-544c-8b3c-c46539ac58c5
-- title:
--   Auto: aux gaussian Bump Decomposition var Rho2 Frequency continuous
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the third frequency component is continuous.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14427-L14478
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14427-L14478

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

theorem Auto.aux_gaussianBumpDecomposition_varRho2Frequency_continuous (phiHat : ℝ → ℂ)
    (hphi : Continuous phiHat)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ muPlus) :
    Continuous
      (fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) := by sorry
