-- Prove2me | Theorems.hex_49.hex_0f.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_partialSum
-- name    : Auto.aux_derivativeDiagonalSquareRoot_coefficient_partialSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:19.53352+00:00
-- url     : https://prove2.me/theorems/490f8c0a-f97f-4b5b-b78c-3a34fda47552
-- title:
--   Auto: aux derivative Diagonal Square Root coefficient partial Sum
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this evaluates the finite coefficient mass.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8879-L8893
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8879-L8893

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

theorem Auto.aux_derivativeDiagonalSquareRoot_coefficient_partialSum (n : ℕ) :
    ∑ i ∈ Finset.range n, aux_sqrtGaussianCoefficient i =
      1 - (2 * (n : ℝ) + 2) * aux_sqrtGaussianCoefficient n := by sorry
