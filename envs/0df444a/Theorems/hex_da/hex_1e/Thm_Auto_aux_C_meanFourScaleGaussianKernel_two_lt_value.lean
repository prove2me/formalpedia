-- Prove2me | Theorems.hex_da.hex_1e.Thm_Auto_aux_C_meanFourScaleGaussianKernel_two_lt_value
-- name    : Auto.aux_C_meanFourScaleGaussianKernel_two_lt_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:40.198607+00:00
-- url     : https://prove2.me/theorems/da1e7171-a0e5-4728-af7c-7e51b6e00c98
-- title:
--   Auto: aux C mean Four Scale Gaussian Kernel two lt value
-- statement:
--   The exact finite numerical upper bound at order two for the mean four-scale
--   Gaussian-kernel constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16494-L16532
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L16494-L16532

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

theorem Auto.aux_C_meanFourScaleGaussianKernel_two_lt_value :
    C_meanFourScaleGaussianKernel 2 < 20397963318112 := by sorry
