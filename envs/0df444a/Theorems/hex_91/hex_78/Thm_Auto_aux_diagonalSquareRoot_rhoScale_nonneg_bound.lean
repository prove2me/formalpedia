-- Prove2me | Theorems.hex_91.hex_78.Thm_Auto_aux_diagonalSquareRoot_rhoScale_nonneg_bound
-- name    : Auto.aux_diagonalSquareRoot_rhoScale_nonneg_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:53.001305+00:00
-- url     : https://prove2.me/theorems/91789ade-d47e-5411-9b4e-a8f3e0ad7ef9
-- title:
--   Auto: aux diagonal Square Root rho Scale nonneg bound
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this rescales the decay estimate for the square-root-Gaussian
--   kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8251-L8266
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8251-L8266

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

theorem Auto.aux_diagonalSquareRoot_rhoScale_nonneg_bound (r y : ℝ) (hr : 0 < r) :
    0 ≤ aux_diagonalSquareRoot_rhoScale r y ∧
      aux_diagonalSquareRoot_rhoScale r y ≤
        C_squareRootGaussianDecay * scaledBracketBump 2 r y := by sorry
