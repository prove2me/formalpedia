-- Prove2me | Theorems.hex_68.hex_f3.Thm_Auto_aux_standardBumpIntervalDensity_integrable
-- name    : Auto.aux_standardBumpIntervalDensity_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:09:48.243739+00:00
-- url     : https://prove2.me/theorems/68f3ec9e-2020-4b01-949b-fc4711d148e6
-- title:
--   Auto: aux standard Bump Interval Density integrable
-- statement:
--   For `Auto.standardBumpProperties`, every normalized interval
--    density is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L843-L846
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L843-L846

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

theorem Auto.aux_standardBumpIntervalDensity_integrable (r : ℝ) :
    Integrable (aux_standardBumpIntervalDensity r) := by sorry
