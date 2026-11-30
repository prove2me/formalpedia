-- Prove2me | Theorems.hex_ca.hex_9e.Thm_Auto_aux_constantDiagonalSquareRoot_two
-- name    : Auto.aux_constantDiagonalSquareRoot_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:57:57.154938+00:00
-- url     : https://prove2.me/theorems/ca9ea2d2-34ec-512e-82d0-2be798b6824e
-- title:
--   Auto: aux constant Diagonal Square Root two
-- statement:
--   For `constantDiagonalSquareRoot`, this evaluates the fixed `N = 2` constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9863-L9868
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9863-L9868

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

theorem Auto.aux_constantDiagonalSquareRoot_two :
    C_diagonalSquareRoot 2 = 51 * 2 ^ 6 * Real.sqrt 2 := by sorry
