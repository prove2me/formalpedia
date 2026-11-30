-- Prove2me | Theorems.hex_b2.hex_cd.Thm_Auto_aux_C_secondGaussianEstimate_two_lt_value
-- name    : Auto.aux_C_secondGaussianEstimate_two_lt_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:06:54.159967+00:00
-- url     : https://prove2.me/theorems/b2cdc448-ba6a-5c95-a73e-dd66c8f754a1
-- title:
--   Auto: aux C second Gaussian Estimate two lt value
-- statement:
--   The sharp direct-substitution second-Gaussian estimate at order two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13952-L14012
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13952-L14012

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

theorem Auto.aux_C_secondGaussianEstimate_two_lt_value :
    C_secondGaussianEstimate 2 < 159359088384 := by sorry
