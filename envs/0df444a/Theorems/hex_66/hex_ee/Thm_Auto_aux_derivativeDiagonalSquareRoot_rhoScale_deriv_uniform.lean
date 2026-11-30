-- Prove2me | Theorems.hex_66.hex_ee.Thm_Auto_aux_derivativeDiagonalSquareRoot_rhoScale_deriv_uniform
-- name    : Auto.aux_derivativeDiagonalSquareRoot_rhoScale_deriv_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:43.50143+00:00
-- url     : https://prove2.me/theorems/66ee0485-2ce1-4581-bf5f-599b3a9821f4
-- title:
--   Auto: aux derivative Diagonal Square Root rho Scale deriv uniform
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_differentiable`, this turns the scaled kernel derivative
--   estimate into a uniform bound.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9353-L9366
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9353-L9366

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

theorem Auto.aux_derivativeDiagonalSquareRoot_rhoScale_deriv_uniform {r x : ℝ} (hr : 0 < r) :
    |deriv (aux_diagonalSquareRoot_rhoScale r) x| ≤
      C_gaussianBumpDecay 1 2 * r⁻¹ * r⁻¹ := by sorry
