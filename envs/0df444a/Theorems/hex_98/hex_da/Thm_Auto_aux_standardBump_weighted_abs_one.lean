-- Prove2me | Theorems.hex_98.hex_da.Thm_Auto_aux_standardBump_weighted_abs_one
-- name    : Auto.aux_standardBump_weighted_abs_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:49.894651+00:00
-- url     : https://prove2.me/theorems/98da40a8-fc5f-4546-8616-67570a4e725a
-- title:
--   Auto: aux standard Bump weighted abs one
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   combines the bounded and three-factor branches into the first sharp weighted estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3707-L3759
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3707-L3759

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

theorem Auto.aux_standardBump_weighted_abs_one (x : ℝ) :
    |x| * |standardBump x| ≤ 4 * (1 + x ^ 2)⁻¹ := by sorry
