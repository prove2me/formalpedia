-- Prove2me | Theorems.hex_8b.hex_c6.Thm_Auto_aux_fourScaleGaussian_t_lower_bound
-- name    : Auto.aux_fourScaleGaussian_t_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:05.122271+00:00
-- url     : https://prove2.me/theorems/8bc6a5dc-e028-5318-9e52-2df299742d75
-- title:
--   Auto: aux four Scale Gaussian t lower bound
-- statement:
--   The normalized separation parameter is at least `sqrt 3 / 2`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15155-L15181
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15155-L15181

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

theorem Auto.aux_fourScaleGaussian_t_lower_bound
    {muMinus muPlus lambdaMinus lambdaPlus : ℝ}
    (hmuMinus : 0 < muMinus) (hmuPlus : 0 < muPlus)
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hscale0 : 2 * muMinus ≤ 2 * lambdaMinus)
    (hscale1 : 2 * lambdaMinus ≤ lambdaPlus)
    (hscale2 : lambdaPlus ≤ muPlus) :
    Real.sqrt 3 / 2 ≤
      Real.sqrt (muPlus ^ 2 - muMinus ^ 2) / lambdaPlus := by sorry
