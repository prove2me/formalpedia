-- Prove2me | Theorems.hex_51.hex_80.Thm_Auto_aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bound
-- name    : Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:19.538476+00:00
-- url     : https://prove2.me/theorems/5180fbb3-49bc-47ee-9d31-83aed0b073d1
-- title:
--   Auto: aux derivative Diagonal Square Root gaussian Rescale deriv bound
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this rescales the first-order Gaussian bump estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8837-L8854
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8837-L8854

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

theorem Auto.aux_derivativeDiagonalSquareRoot_gaussianRescale_deriv_bound
    (s x : ℝ) (hs : 0 < s) (N : ℕ) :
    |deriv (gaussianRescale s) x| ≤
      s⁻¹ * C_gaussianBumpDecay 1 N * scaledBracketBump N s x := by sorry
