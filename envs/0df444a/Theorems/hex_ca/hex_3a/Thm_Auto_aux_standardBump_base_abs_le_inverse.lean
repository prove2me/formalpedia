-- Prove2me | Theorems.hex_ca.hex_3a.Thm_Auto_aux_standardBump_base_abs_le_inverse
-- name    : Auto.aux_standardBump_base_abs_le_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:30.130325+00:00
-- url     : https://prove2.me/theorems/ca3a9503-a13b-536c-9641-74ea27208e0b
-- title:
--   Auto: aux standard Bump base abs le inverse
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   is the inverse-absolute-value bound for the initial long sinc factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3553-L3561
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3553-L3561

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

theorem Auto.aux_standardBump_base_abs_le_inverse (x : ℝ) (hx : x ≠ 0) :
    |aux_intervalIndicatorFourier (3 / 4) x| ≤ (Real.pi * |x|)⁻¹ := by sorry
