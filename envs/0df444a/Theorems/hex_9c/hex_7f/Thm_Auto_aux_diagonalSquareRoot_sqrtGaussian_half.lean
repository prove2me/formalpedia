-- Prove2me | Theorems.hex_9c.hex_7f.Thm_Auto_aux_diagonalSquareRoot_sqrtGaussian_half
-- name    : Auto.aux_diagonalSquareRoot_sqrtGaussian_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:16:45.612618+00:00
-- url     : https://prove2.me/theorems/9c7f2895-ab69-5f8e-89c1-15de3118c0fa
-- title:
--   Auto: aux diagonal Square Root sqrt Gaussian half
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this is the square-root identity for the Gaussian factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7937-L7948
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7937-L7948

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

theorem Auto.aux_diagonalSquareRoot_sqrtGaussian_half (z : ℝ) :
    Real.sqrt (Auto.gaussian z) =
      Auto.gaussian (z * (Real.sqrt 2)⁻¹) := by sorry
