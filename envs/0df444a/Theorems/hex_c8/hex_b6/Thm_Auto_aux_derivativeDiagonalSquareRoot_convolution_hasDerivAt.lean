-- Prove2me | Theorems.hex_c8.hex_b6.Thm_Auto_aux_derivativeDiagonalSquareRoot_convolution_hasDerivAt
-- name    : Auto.aux_derivativeDiagonalSquareRoot_convolution_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:57.215644+00:00
-- url     : https://prove2.me/theorems/c8b6f4ea-c953-4243-997c-f85b5a506740
-- title:
--   Auto: aux derivative Diagonal Square Root convolution has Deriv At
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_differentiable`, this differentiates the convolution term in the
--   diagonal representation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9406-L9427
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9406-L9427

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

theorem Auto.aux_derivativeDiagonalSquareRoot_convolution_hasDerivAt (s r x : ℝ)
    (hs : 0 < s) (hr : 0 < r) :
    Integrable (fun y : ℝ => gaussianRescale s y *
      deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)) ∧
      HasDerivAt (fun z : ℝ => ∫ y : ℝ, gaussianRescale s y *
        aux_diagonalSquareRoot_rhoScale r (z - y))
        (∫ y : ℝ, gaussianRescale s y *
          deriv (aux_diagonalSquareRoot_rhoScale r) (x - y)) x := by sorry
