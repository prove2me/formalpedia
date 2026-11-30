-- Prove2me | Theorems.hex_4b.hex_78.Thm_Auto_aux_derivativeDiagonalSquareRoot_derivTerms_majorant_summable
-- name    : Auto.aux_derivativeDiagonalSquareRoot_derivTerms_majorant_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:31.577801+00:00
-- url     : https://prove2.me/theorems/4b78e4c0-18ab-50b3-8807-a07bd1371fd4
-- title:
--   Auto: aux derivative Diagonal Square Root deriv Terms majorant summable
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this makes the bracket majorant for differentiated
--   mixture terms summable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9155-L9159
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9155-L9159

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

theorem Auto.aux_derivativeDiagonalSquareRoot_derivTerms_majorant_summable (x : ℝ) : Summable
    (fun n : ℕ => C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 *
      aux_sqrtGaussianCoefficient n) := by sorry
