-- Prove2me | Theorems.hex_75.hex_a2.Thm_Auto_aux_standardBump_fourier_iteratedDeriv_le_one
-- name    : Auto.aux_standardBump_fourier_iteratedDeriv_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:48:43.241055+00:00
-- url     : https://prove2.me/theorems/75a237c3-1e24-5555-bbff-7e57cc3ed9d1
-- title:
--   Auto: aux standard Bump fourier iterated Deriv le one
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this is the order-one sharp Fourier
--   profile estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3884-L3910
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3884-L3910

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

theorem Auto.aux_standardBump_fourier_iteratedDeriv_le_one (xi : ℝ) :
    ‖iteratedDeriv 1 (FourierTransform.fourier
      (fun x : ℝ => (standardBump x : ℂ))) xi‖ ≤ (2 : ℝ) ^ 7 := by sorry
