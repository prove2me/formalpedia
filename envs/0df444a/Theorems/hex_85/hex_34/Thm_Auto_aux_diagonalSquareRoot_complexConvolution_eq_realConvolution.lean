-- Prove2me | Theorems.hex_85.hex_34.Thm_Auto_aux_diagonalSquareRoot_complexConvolution_eq_realConvolution
-- name    : Auto.aux_diagonalSquareRoot_complexConvolution_eq_realConvolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:08.119941+00:00
-- url     : https://prove2.me/theorems/85346a84-48f8-4d55-9322-01be96c19bf2
-- title:
--   Auto: aux diagonal Square Root complex Convolution eq real Convolution
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this turns the complex convolution in the Fourier representation into
--   the real convolution used by the manuscript.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8212-L8226
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8212-L8226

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

theorem Auto.aux_diagonalSquareRoot_complexConvolution_eq_realConvolution (a r x : ℝ) :
    ((fun y : ℝ => (gaussianRescale a y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      fun y : ℝ => (r⁻¹ : ℝ) • aux_sqrtGaussianKernel (r⁻¹ * y)) x =
      (∫ y : ℝ, gaussianRescale a (x - y) * aux_diagonalSquareRoot_rhoScale r y : ℝ) := by sorry
