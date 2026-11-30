-- Prove2me | Theorems.hex_a7.hex_e7.Thm_Auto_aux_standardBump_abs_le_majorant
-- name    : Auto.aux_standardBump_abs_le_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:01.043065+00:00
-- url     : https://prove2.me/theorems/a7e73065-4c7b-5019-bd4d-edae9688df36
-- title:
--   Auto: aux standard Bump abs le majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorems
--   `standardBumpProperties_l1Convergence` and `standardBumpProperties_linfConvergence`, this passes
--   the finite two-sinc majorant to the pointwise standard-bump limit.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1881-L1889
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1881-L1889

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

theorem Auto.aux_standardBump_abs_le_majorant (x : ℝ) :
    |standardBump x| ≤ 12 * (1 + x ^ 2)⁻¹ := by sorry
