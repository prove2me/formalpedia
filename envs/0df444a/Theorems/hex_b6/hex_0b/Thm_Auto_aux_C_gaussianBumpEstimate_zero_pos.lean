-- Prove2me | Theorems.hex_b6.hex_0b.Thm_Auto_aux_C_gaussianBumpEstimate_zero_pos
-- name    : Auto.aux_C_gaussianBumpEstimate_zero_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:51:07.860376+00:00
-- url     : https://prove2.me/theorems/b60b2cdf-5783-5b0e-b5e8-9c3e91692302
-- title:
--   Auto: aux C gaussian Bump Estimate zero pos
-- statement:
--   Positivity of the zero-order Gaussian-bump constant, used for strict finite estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13947-L13949
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13947-L13949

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

theorem Auto.aux_C_gaussianBumpEstimate_zero_pos : 0 < C_gaussianBumpEstimate 0 := by sorry
