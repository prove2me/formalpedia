-- Prove2me | Theorems.hex_80.hex_fd.Thm_Auto_aux_deriv_complexOfReal_pow
-- name    : Auto.aux_deriv_complexOfReal_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:24.548627+00:00
-- url     : https://prove2.me/theorems/80fd36cb-79f6-4121-9941-0b5ab9858476
-- title:
--   Auto: aux deriv complex Of Real pow
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this computes the first derivative of the
--   real restriction of a complex monomial.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3116-L3125
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3116-L3125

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

theorem Auto.aux_deriv_complexOfReal_pow (k : ℕ) (x : ℝ) :
    deriv (fun t : ℝ => (t : ℂ) ^ k) x =
      (k : ℂ) * (x : ℂ) ^ (k - 1) := by sorry
