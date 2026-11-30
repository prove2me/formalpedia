-- Prove2me | Theorems.hex_5a.hex_58.Thm_Auto_aux_constantDerivativeDiagonalSquareRoot_two
-- name    : Auto.aux_constantDerivativeDiagonalSquareRoot_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:16.0698+00:00
-- url     : https://prove2.me/theorems/5a586ef5-b721-4fb8-b6fe-12648e55f5dc
-- title:
--   Auto: aux constant Derivative Diagonal Square Root two
-- statement:
--   For `constantDerivativeDiagonalSquareRoot`, this evaluates the fixed `N = 2`
--   constant using the retained stronger Gaussian coefficient `38`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9942-L9957
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9942-L9957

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

theorem Auto.aux_constantDerivativeDiagonalSquareRoot_two :
    C_derivativeDiagonalSquareRoot 2 = 9 * 2 ^ 10 * Real.sqrt 19 := by sorry
