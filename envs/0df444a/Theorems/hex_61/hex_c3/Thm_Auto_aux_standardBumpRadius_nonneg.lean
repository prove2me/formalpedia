-- Prove2me | Theorems.hex_61.hex_c3.Thm_Auto_aux_standardBumpRadius_nonneg
-- name    : Auto.aux_standardBumpRadius_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:42:03.799055+00:00
-- url     : https://prove2.me/theorems/61c3a6ad-46c6-5af9-9a64-f384952f046d
-- title:
--   Auto: aux standard Bump Radius nonneg
-- statement:
--   For `Auto.standardBumpProperties`, the short interval radii
--    are nonnegative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L701-L702
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L701-L702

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

theorem Auto.aux_standardBumpRadius_nonneg (i : ℕ) : 0 ≤ aux_standardBumpRadius i := by sorry
