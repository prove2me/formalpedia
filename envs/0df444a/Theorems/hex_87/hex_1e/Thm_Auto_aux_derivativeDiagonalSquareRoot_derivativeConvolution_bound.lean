-- Prove2me | Theorems.hex_87.hex_1e.Thm_Auto_aux_derivativeDiagonalSquareRoot_derivativeConvolution_bound
-- name    : Auto.aux_derivativeDiagonalSquareRoot_derivativeConvolution_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:55:59.950139+00:00
-- url     : https://prove2.me/theorems/871e0b10-5650-50e7-b166-4bb674019557
-- title:
--   Auto: aux derivative Diagonal Square Root derivative Convolution bound
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this is the two-bump bound for the differentiated
--   convolution in the diagonal representation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9436-L9530
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9436-L9530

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

theorem Auto.aux_derivativeDiagonalSquareRoot_derivativeConvolution_bound (sigma r x : ℝ)
    (hsigma : 0 < sigma) (hr : 0 < r) (hsigma_r : sigma ≤ r) :
    |∫ y : ℝ, gaussianRescale sigma y *
        deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)| ≤
      C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2 *
        r⁻¹ * scaledBracketBump 2 r x := by sorry
