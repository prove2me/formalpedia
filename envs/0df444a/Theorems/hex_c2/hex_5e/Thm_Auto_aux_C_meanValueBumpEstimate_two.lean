-- Prove2me | Theorems.hex_c2.hex_5e.Thm_Auto_aux_C_meanValueBumpEstimate_two
-- name    : Auto.aux_C_meanValueBumpEstimate_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:25.169469+00:00
-- url     : https://prove2.me/theorems/c25e4b95-6e87-42b5-9763-981981c41213
-- title:
--   Auto: aux C mean Value Bump Estimate two
-- statement:
--   The pass-8 mean-value constant has the stated finite-order value.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4754-L4773
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4754-L4773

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

theorem Auto.aux_C_meanValueBumpEstimate_two :
    C_meanValueBumpEstimate 2 = 8 := by sorry
