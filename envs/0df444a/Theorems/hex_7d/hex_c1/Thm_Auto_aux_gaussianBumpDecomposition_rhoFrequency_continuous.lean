-- Prove2me | Theorems.hex_7d.hex_c1.Thm_Auto_aux_gaussianBumpDecomposition_rhoFrequency_continuous
-- name    : Auto.aux_gaussianBumpDecomposition_rhoFrequency_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:28.836601+00:00
-- url     : https://prove2.me/theorems/7dc1149d-ad3a-54fe-b845-74f70851977d
-- title:
--   Auto: aux gaussian Bump Decomposition rho Frequency continuous
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the defining frequency multiplier is continuous.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14353-L14395
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14353-L14395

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

theorem Auto.aux_gaussianBumpDecomposition_rhoFrequency_continuous (phiHat : ℝ → ℂ)
    (hphi : Continuous phiHat)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ muPlus) :
    Continuous (fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu) := by sorry
