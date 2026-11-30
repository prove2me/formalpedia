-- Prove2me | Theorems.hex_aa.hex_51.Thm_Auto_aux_intervalDensity_convolution_hasDerivAt
-- name    : Auto.aux_intervalDensity_convolution_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:42.024129+00:00
-- url     : https://prove2.me/theorems/aa51e2b3-ef75-5abe-8aef-f5e0c0414b25
-- title:
--   Auto: aux interval Density convolution has Deriv At
-- statement:
--   For `Auto.standardBumpProperties`, this auxiliary identifies
--    differentiation through one
--   normalized interval convolution with a symmetric difference quotient.  It is used to control
--   successive derivatives of the finite Fourier-side densities.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L871-L936
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L871-L936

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

theorem Auto.aux_intervalDensity_convolution_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f)
    (r x : ℝ) (hr : 0 < r) :
    HasDerivAt
      (fun y : ℝ => (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        aux_standardBumpIntervalDensity r) y)
      ((f (x + r) - f (x - r)) / (2 * r)) x := by sorry
