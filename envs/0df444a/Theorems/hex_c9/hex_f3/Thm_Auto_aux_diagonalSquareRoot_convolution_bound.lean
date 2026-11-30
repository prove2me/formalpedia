-- Prove2me | Theorems.hex_c9.hex_f3.Thm_Auto_aux_diagonalSquareRoot_convolution_bound
-- name    : Auto.aux_diagonalSquareRoot_convolution_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:11.936547+00:00
-- url     : https://prove2.me/theorems/c9f374b1-c843-46d8-be7f-6e9fc9d4f480
-- title:
--   Auto: aux diagonal Square Root convolution bound
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this is the two-bump estimate for the convolution term in the
--   diagonal representation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8359-L8442
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8359-L8442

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

theorem Auto.aux_diagonalSquareRoot_convolution_bound (sigma r x : ℝ)
    (hsigma : 0 < sigma) (hr : 0 < r) (hsigma_r : sigma ≤ r) :
    |∫ y : ℝ, gaussianRescale sigma (x - y) * aux_diagonalSquareRoot_rhoScale r y| ≤
      C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 r x := by sorry
