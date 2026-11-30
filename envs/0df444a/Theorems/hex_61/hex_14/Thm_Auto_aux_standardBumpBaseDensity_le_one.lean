-- Prove2me | Theorems.hex_61.hex_14.Thm_Auto_aux_standardBumpBaseDensity_le_one
-- name    : Auto.aux_standardBumpBaseDensity_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:08:49.638472+00:00
-- url     : https://prove2.me/theorems/6114d510-d983-5bb4-9da8-77c11ecf9aae
-- title:
--   Auto: aux standard Bump Base Density le one
-- statement:
--   For `Auto.standardBumpProperties`, the base interval density
--    is bounded by one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L786-L790
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L786-L790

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

theorem Auto.aux_standardBumpBaseDensity_le_one (t : ℝ) :
    aux_standardBumpBaseDensity t ≤ 1 := by sorry
