-- Prove2me | Theorems.hex_99.hex_26.Thm_Auto_aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_uniform
-- name    : Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:44:57.116653+00:00
-- url     : https://prove2.me/theorems/99268d7c-386e-508a-9c31-0aa5c2d0508f
-- title:
--   Auto: aux derivative Diagonal Square Root gaussian Rescale deriv uniform
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this gives the uniform derivative bound for the
--   Gaussian-mixture terms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9018-L9041
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9018-L9041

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

theorem Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_uniform {t x : ℝ}
    (ht : 1 ≤ t) :
    |deriv (gaussianRescale t) x| ≤ C_gaussianBumpDecay 1 2 := by sorry
