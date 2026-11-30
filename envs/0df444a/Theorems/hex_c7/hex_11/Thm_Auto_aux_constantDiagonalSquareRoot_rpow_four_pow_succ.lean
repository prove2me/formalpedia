-- Prove2me | Theorems.hex_c7.hex_11.Thm_Auto_aux_constantDiagonalSquareRoot_rpow_four_pow_succ
-- name    : Auto.aux_constantDiagonalSquareRoot_rpow_four_pow_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:24.076946+00:00
-- url     : https://prove2.me/theorems/c7117e3f-b702-4952-8261-b07316d4ae74
-- title:
--   Auto: aux constant Diagonal Square Root rpow four pow succ
-- statement:
--   For `constantDiagonalSquareRoot`, this normalizes the real power occurring after
--   the Gaussian-base comparison to a natural power of two.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9801-L9811
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9801-L9811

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

theorem Auto.aux_constantDiagonalSquareRoot_rpow_four_pow_succ (N : ℕ) :
    ((4 : ℝ) ^ (N + 1)) ^ ((N : ℝ) / 2) = (2 : ℝ) ^ (N * (N + 1)) := by sorry
