-- Prove2me | Theorems.hex_79.hex_73.Thm_Auto_aux_derivativeDiagonalSquareRoot_derivTerm_le_bracket
-- name    : Auto.aux_derivativeDiagonalSquareRoot_derivTerm_le_bracket
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:50:58.680491+00:00
-- url     : https://prove2.me/theorems/7973669e-827c-4a49-8dab-63b04b31b1a9
-- title:
--   Auto: aux derivative Diagonal Square Root deriv Term le bracket
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this majorizes one differentiated Gaussian-mixture term.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9131-L9146
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9131-L9146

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

theorem Auto.aux_derivativeDiagonalSquareRoot_derivTerm_le_bracket (x : ℝ) (n : ℕ) :
    |aux_sqrtGaussianCoefficient n *
        deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x| ≤
      C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 *
        aux_sqrtGaussianCoefficient n := by sorry
