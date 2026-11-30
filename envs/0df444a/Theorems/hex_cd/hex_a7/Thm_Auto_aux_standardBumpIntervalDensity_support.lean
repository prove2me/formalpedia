-- Prove2me | Theorems.hex_cd.hex_a7.Thm_Auto_aux_standardBumpIntervalDensity_support
-- name    : Auto.aux_standardBumpIntervalDensity_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:34.682932+00:00
-- url     : https://prove2.me/theorems/cda72b21-fe9c-5252-b950-d604ad7dd01e
-- title:
--   Auto: aux standard Bump Interval Density support
-- statement:
--   For `Auto.standardBumpProperties`, a normalized interval
--    density vanishes outside its
--   defining interval.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L820-L826
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L820-L826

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

theorem Auto.aux_standardBumpIntervalDensity_support (r : ℝ) :
    Function.support (aux_standardBumpIntervalDensity r) ⊆ Set.Icc (-r) r := by sorry
