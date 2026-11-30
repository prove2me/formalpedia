-- Prove2me | Theorems.hex_5b.hex_94.Thm_Auto_aux_standardBump_base_abs_le_three
-- name    : Auto.aux_standardBump_base_abs_le_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:14.687134+00:00
-- url     : https://prove2.me/theorems/5b946949-08ce-418b-ae9b-41aa05108438
-- title:
--   Auto: aux standard Bump base abs le three
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_linfConvergence`, this turns the decay of the base sinc factor into the
--   uniform bound used on compact sets.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2081-L2089
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2081-L2089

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

theorem Auto.aux_standardBump_base_abs_le_three (x : ℝ) :
    |aux_intervalIndicatorFourier (3 / 4) x| ≤ 3 := by sorry
