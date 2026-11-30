-- Prove2me | Theorems.hex_5f.hex_19.Thm_Auto_aux_standardBump_aestronglyMeasurable
-- name    : Auto.aux_standardBump_aestronglyMeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:39.896757+00:00
-- url     : https://prove2.me/theorems/5f190ef4-391e-5553-a44b-e6a2e0d3fb29
-- title:
--   Auto: aux standard Bump aestrongly Measurable
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_l1Convergence`, this derives the strong measurability of the limiting
--   standard bump from the continuous finite products and their pointwise limit.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1869-L1874
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1869-L1874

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

theorem Auto.aux_standardBump_aestronglyMeasurable :
    AEStronglyMeasurable standardBump volume := by sorry
