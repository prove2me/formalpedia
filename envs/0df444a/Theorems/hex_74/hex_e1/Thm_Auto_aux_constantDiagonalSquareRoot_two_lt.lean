-- Prove2me | Theorems.hex_74.hex_e1.Thm_Auto_aux_constantDiagonalSquareRoot_two_lt
-- name    : Auto.aux_constantDiagonalSquareRoot_two_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:19.732131+00:00
-- url     : https://prove2.me/theorems/74e18f52-8476-49e8-bb41-ac8cb51852eb
-- title:
--   Auto: aux constant Diagonal Square Root two lt
-- statement:
--   For `constantDiagonalSquareRoot`, this supplies the displayed small numerical bound.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9871-L9877
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9871-L9877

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

theorem Auto.aux_constantDiagonalSquareRoot_two_lt :
    C_diagonalSquareRoot 2 < 2 ^ 13 := by sorry
