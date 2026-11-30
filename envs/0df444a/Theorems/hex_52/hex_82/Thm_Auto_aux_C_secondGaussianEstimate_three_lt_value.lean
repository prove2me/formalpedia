-- Prove2me | Theorems.hex_52.hex_82.Thm_Auto_aux_C_secondGaussianEstimate_three_lt_value
-- name    : Auto.aux_C_secondGaussianEstimate_three_lt_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:51:39.137809+00:00
-- url     : https://prove2.me/theorems/528276a9-3d45-46fd-af71-c7d7baa9ee8b
-- title:
--   Auto: aux C second Gaussian Estimate three lt value
-- statement:
--   The sharp direct-substitution second-Gaussian estimate at order three.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14021-L14110
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14021-L14110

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

theorem Auto.aux_C_secondGaussianEstimate_three_lt_value :
    C_secondGaussianEstimate 3 < 767070519557262336 := by sorry
