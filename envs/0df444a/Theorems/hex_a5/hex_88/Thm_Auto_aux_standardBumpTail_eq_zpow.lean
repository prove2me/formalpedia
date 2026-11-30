-- Prove2me | Theorems.hex_a5.hex_88.Thm_Auto_aux_standardBumpTail_eq_zpow
-- name    : Auto.aux_standardBumpTail_eq_zpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:10.836066+00:00
-- url     : https://prove2.me/theorems/a5888fce-510c-4bd2-ac8a-864fac8befb1
-- title:
--   Auto: aux standard Bump Tail eq zpow
-- statement:
--   For `Auto.standardBumpProperties`, this converts the finite
--    tail radius to the manuscript's
--   integer-exponent notation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L739-L745
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L739-L745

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

theorem Auto.aux_standardBumpTail_eq_zpow (n : ℕ) :
    (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ) - 2) := by sorry
