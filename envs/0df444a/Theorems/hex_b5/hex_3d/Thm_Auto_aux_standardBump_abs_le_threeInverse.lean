-- Prove2me | Theorems.hex_b5.hex_3d.Thm_Auto_aux_standardBump_abs_le_threeInverse
-- name    : Auto.aux_standardBump_abs_le_threeInverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:32.840822+00:00
-- url     : https://prove2.me/theorems/b53de1fb-dbec-594a-965f-8f456d2bcc97
-- title:
--   Auto: aux standard Bump abs le three Inverse
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   passes the three-factor inverse decay estimate from finite products to the standard bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3568-L3607
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3568-L3607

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

theorem Auto.aux_standardBump_abs_le_threeInverse (x : ℝ) (hx : x ≠ 0) :
    |standardBump x| ≤ 32 * (Real.pi * |x|)⁻¹ ^ 3 := by sorry
