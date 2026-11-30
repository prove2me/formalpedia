-- Prove2me | Theorems.hex_d0.hex_6b.Thm_Auto_aux_standardBumpFiniteDensity_three_second_deriv_bound
-- name    : Auto.aux_standardBumpFiniteDensity_three_second_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:29.62431+00:00
-- url     : https://prove2.me/theorems/d06b49df-d91e-595b-9afc-95b8428400e4
-- title:
--   Auto: aux standard Bump Finite Density three second deriv bound
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, the second
--   derivative of the third density is bounded by 128.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2513-L2518
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2513-L2518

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

theorem Auto.aux_standardBumpFiniteDensity_three_second_deriv_bound (x : ℝ) :
    |deriv (deriv (aux_standardBumpFiniteDensity 3)) x| ≤ 128 := by sorry
