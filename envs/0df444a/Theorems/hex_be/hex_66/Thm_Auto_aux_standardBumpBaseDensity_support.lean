-- Prove2me | Theorems.hex_be.hex_66.Thm_Auto_aux_standardBumpBaseDensity_support
-- name    : Auto.aux_standardBumpBaseDensity_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:51.40591+00:00
-- url     : https://prove2.me/theorems/be66af09-f77b-4c81-a70b-b05c41a11032
-- title:
--   Auto: aux standard Bump Base Density support
-- statement:
--   For `Auto.standardBumpProperties`, the base density vanishes
--    outside its defining interval.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L765-L772
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L765-L772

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

theorem Auto.aux_standardBumpBaseDensity_support :
    Function.support aux_standardBumpBaseDensity ⊆
      Set.Icc (-(3 / 4 : ℝ)) (3 / 4) := by sorry
