-- Prove2me | Theorems.hex_b2.hex_9f.Thm_Auto_aux_derivativeDiagonalSquareRoot_derivTerms_summable
-- name    : Auto.aux_derivativeDiagonalSquareRoot_derivTerms_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:34.715946+00:00
-- url     : https://prove2.me/theorems/b29fe8ac-3f90-4785-bdce-a113095a4768
-- title:
--   Auto: aux derivative Diagonal Square Root deriv Terms summable
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this supplies summability of the differentiated
--   Gaussian-mixture terms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9108-L9123
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9108-L9123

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

theorem Auto.aux_derivativeDiagonalSquareRoot_derivTerms_summable (x : ℝ) : Summable
    (fun n : ℕ => aux_sqrtGaussianCoefficient n *
      deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x) := by sorry
