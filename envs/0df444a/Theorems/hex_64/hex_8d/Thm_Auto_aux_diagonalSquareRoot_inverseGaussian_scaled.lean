-- Prove2me | Theorems.hex_64.hex_8d.Thm_Auto_aux_diagonalSquareRoot_inverseGaussian_scaled
-- name    : Auto.aux_diagonalSquareRoot_inverseGaussian_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:54.367937+00:00
-- url     : https://prove2.me/theorems/648d38b6-a647-4048-bb86-835a82d78ce1
-- title:
--   Auto: aux diagonal Square Root inverse Gaussian scaled
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this evaluates the inverse transform of a scaled Gaussian.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7986-L7996
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7986-L7996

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

theorem Auto.aux_diagonalSquareRoot_inverseGaussian_scaled (a x : ℝ) (ha : 0 < a) :
    FourierTransformInv.fourierInv (fun ξ : ℝ => (Auto.gaussian (a * ξ) : ℂ)) x =
      (gaussianRescale a x : ℂ) := by sorry
