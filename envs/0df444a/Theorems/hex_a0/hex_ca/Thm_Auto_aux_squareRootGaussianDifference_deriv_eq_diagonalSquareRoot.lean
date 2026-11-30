-- Prove2me | Theorems.hex_a0.hex_ca.Thm_Auto_aux_squareRootGaussianDifference_deriv_eq_diagonalSquareRoot
-- name    : Auto.aux_squareRootGaussianDifference_deriv_eq_diagonalSquareRoot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:21:19.688111+00:00
-- url     : https://prove2.me/theorems/a0ca77da-b70a-5470-81dc-c34844fd11d2
-- title:
--   Auto: aux square Root Gaussian Difference deriv eq diagonal Square Root
-- statement:
--   This auxiliary derivative identity transfers the derivative estimate for the diagonal
--   square-root kernel to the cosine-integral multiplier `s(a,j)`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L142-L148
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L142-L148

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_squareRootGaussianDifference_deriv_eq_diagonalSquareRoot {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) (x : ℝ) :
    deriv (squareRootGaussianDifference a ha j) x =
      deriv (diagonalSquareRoot (a (j - 1)) (a j)) x := by sorry
