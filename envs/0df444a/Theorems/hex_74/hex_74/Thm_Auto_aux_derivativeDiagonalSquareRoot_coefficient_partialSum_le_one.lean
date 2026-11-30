-- Prove2me | Theorems.hex_74.hex_74.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_partialSum_le_one
-- name    : Auto.aux_derivativeDiagonalSquareRoot_coefficient_partialSum_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:01.598865+00:00
-- url     : https://prove2.me/theorems/74741a21-e5d7-5211-9a8e-f37591b56dad
-- title:
--   Auto: aux derivative Diagonal Square Root coefficient partial Sum le one
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this gives the finite partial-sum bound for the
--   positive Gaussian-mixture coefficients.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8902-L8908
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8902-L8908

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

theorem Auto.aux_derivativeDiagonalSquareRoot_coefficient_partialSum_le_one (n : ℕ) :
    ∑ i ∈ Finset.range n, aux_sqrtGaussianCoefficient i ≤ 1 := by sorry
