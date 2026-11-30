-- Prove2me | Theorems.hex_d2.hex_54.Thm_Auto_aux_standardBump_sinc_factor_abs_le_inverse
-- name    : Auto.aux_standardBump_sinc_factor_abs_le_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:41.033624+00:00
-- url     : https://prove2.me/theorems/d254b124-4170-40dd-9d06-333dd9772815
-- title:
--   Auto: aux standard Bump sinc factor abs le inverse
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   converts each short sinc factor into its sharp inverse-absolute-value bound away from zero.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3522-L3546
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3522-L3546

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

theorem Auto.aux_standardBump_sinc_factor_abs_le_inverse (i : ℕ) (x : ℝ) (hx : x ≠ 0) :
    |Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)| ≤
      (2 : ℝ) ^ (i + 2) * (Real.pi * |x|)⁻¹ := by sorry
