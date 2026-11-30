-- Prove2me | Theorems.hex_d3.hex_22.Thm_Auto_aux_norm_fourierPhase_sub_one_le
-- name    : Auto.aux_norm_fourierPhase_sub_one_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:11.733308+00:00
-- url     : https://prove2.me/theorems/d32247b5-aa1c-52f6-bbe6-dfd0913b6fa0
-- title:
--   Auto: aux norm fourier Phase sub one le
-- statement:
--   For `Auto.meanValueBumpEstimate` and `meanValueBumpEstimate`,
--    this is the
--   elementary mean-value estimate for the Fourier phase difference.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4889-L4899
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4889-L4899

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

theorem Auto.aux_norm_fourierPhase_sub_one_le (xi y : ℝ) :
    ‖(Real.fourierChar (xi * y)).1 - 1‖ ≤ 2 * Real.pi * |xi| * |y| := by sorry
