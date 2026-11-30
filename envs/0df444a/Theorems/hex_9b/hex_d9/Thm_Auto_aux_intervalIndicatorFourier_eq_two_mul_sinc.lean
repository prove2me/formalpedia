-- Prove2me | Theorems.hex_9b.hex_d9.Thm_Auto_aux_intervalIndicatorFourier_eq_two_mul_sinc
-- name    : Auto.aux_intervalIndicatorFourier_eq_two_mul_sinc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:21:04.380053+00:00
-- url     : https://prove2.me/theorems/9bd93aee-7628-5351-a72b-000621d19d18
-- title:
--   Auto: aux interval Indicator Fourier eq two mul sinc
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   rewrites the Fourier transform of an interval indicator in the sinc form used to control the
--   finite products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L417-L427
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L417-L427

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

theorem Auto.aux_intervalIndicatorFourier_eq_two_mul_sinc (r x : ℝ) :
    aux_intervalIndicatorFourier r x =
      2 * r * Real.sinc (2 * Real.pi * r * x) := by sorry
