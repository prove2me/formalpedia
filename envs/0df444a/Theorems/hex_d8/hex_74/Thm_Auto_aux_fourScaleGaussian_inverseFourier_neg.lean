-- Prove2me | Theorems.hex_d8.hex_74.Thm_Auto_aux_fourScaleGaussian_inverseFourier_neg
-- name    : Auto.aux_fourScaleGaussian_inverseFourier_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:48.184852+00:00
-- url     : https://prove2.me/theorems/d874e907-5496-5024-a34d-07905fff2ff2
-- title:
--   Auto: aux four Scale Gaussian inverse Fourier neg
-- statement:
--   Inverse Fourier transform commutes with negation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15066-L15072
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15066-L15072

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

theorem Auto.aux_fourScaleGaussian_inverseFourier_neg (f : ℝ → ℂ) :
    FourierTransformInv.fourierInv (fun xi : ℝ => -f xi) =
      fun x : ℝ => -FourierTransformInv.fourierInv f x := by sorry
