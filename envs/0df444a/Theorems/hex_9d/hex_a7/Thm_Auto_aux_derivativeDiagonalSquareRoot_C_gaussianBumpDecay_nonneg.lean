-- Prove2me | Theorems.hex_9d.hex_a7.Thm_Auto_aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg
-- name    : Auto.aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:15:21.286261+00:00
-- url     : https://prove2.me/theorems/9da7e5cd-d7b2-53b9-8e16-dc4183de3fea
-- title:
--   Auto: aux derivative Diagonal Square Root C gaussian Bump Decay nonneg
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this records positivity of the Gaussian bump constants.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8939-L8943
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8939-L8943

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

theorem Auto.aux_derivativeDiagonalSquareRoot_C_gaussianBumpDecay_nonneg (m N : ℕ) :
    0 ≤ C_gaussianBumpDecay m N := by sorry
