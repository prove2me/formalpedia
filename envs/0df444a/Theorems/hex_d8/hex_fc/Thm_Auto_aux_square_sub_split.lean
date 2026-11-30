-- Prove2me | Theorems.hex_d8.hex_fc.Thm_Auto_aux_square_sub_split
-- name    : Auto.aux_square_sub_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:47.559642+00:00
-- url     : https://prove2.me/theorems/d8fc39a1-003e-5c9f-aa02-fba7d95121f1
-- title:
--   Auto: aux square sub split
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this bounds the two quadratic exponents
--   arising in one Leibniz summand.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4126-L4129
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4126-L4129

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

theorem Auto.aux_square_sub_split (N i : ℕ) (hi : i ≤ N) :
    i ^ 2 + (N - i) ^ 2 ≤ N ^ 2 := by sorry
