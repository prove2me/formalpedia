-- Prove2me | Theorems.hex_7f.hex_10.Thm_Auto_aux_fourScaleGaussian_normalized_parameters
-- name    : Auto.aux_fourScaleGaussian_normalized_parameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:57:28.192229+00:00
-- url     : https://prove2.me/theorems/7f103fec-b5b2-48af-a396-d7e065f07bfa
-- title:
--   Auto: aux four Scale Gaussian normalized parameters
-- statement:
--   The rescaled parameters obey the hypotheses of the Gaussian multiplier estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15184-L15227
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15184-L15227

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

theorem Auto.aux_fourScaleGaussian_normalized_parameters
    {muMinus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus) (hlambdaMinus : 0 < lambdaMinus)
    (hlambdaPlus : 0 < lambdaPlus)
    (hscale0 : 2 * muMinus ≤ 2 * lambdaMinus)
    (hscale1 : 2 * lambdaMinus ≤ lambdaPlus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    0 ≤ muMinus * Real.sqrt |nu| / lambdaMinus ∧
      muMinus * Real.sqrt |nu| / lambdaMinus ≤ 1 ∧
      0 ≤ muMinus * Real.sqrt |nu| / lambdaPlus ∧
      muMinus * Real.sqrt |nu| / lambdaPlus ≤ 1 ∧
      0 < muMinus * Real.sqrt |nu| / lambdaPlus ∧
      muMinus * Real.sqrt |nu| / lambdaPlus ≤ lambdaMinus / lambdaPlus ∧
      lambdaMinus / lambdaPlus ≤ 1 / 2 := by sorry
