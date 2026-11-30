-- Prove2me | Theorems.hex_70.hex_4e.Thm_Auto_aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bracket
-- name    : Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bracket
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:20.585389+00:00
-- url     : https://prove2.me/theorems/704ec8c5-f2b8-561b-8f62-ea7b6dd7612e
-- title:
--   Auto: aux derivative Diagonal Square Root gaussian Rescale deriv bracket
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this gives an unscaled bracket bound for derivatives
--   of unit-or-larger Gaussian rescalings.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8997-L9009
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8997-L9009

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

theorem Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bracket {t x : ℝ}
    (ht : 1 ≤ t) :
    |deriv (gaussianRescale t) x| ≤ C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 := by sorry
