-- Prove2me | Theorems.hex_85.hex_e0.Thm_Auto_aux_standardBumpFiniteDensity_four_deriv_bound
-- name    : Auto.aux_standardBumpFiniteDensity_four_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:47.429969+00:00
-- url     : https://prove2.me/theorems/85e09673-732d-4813-9116-b17beae91969
-- title:
--   Auto: aux standard Bump Finite Density four deriv bound
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, bound the
--   first derivative of the fourth finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2601-L2606
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2601-L2606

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

theorem Auto.aux_standardBumpFiniteDensity_four_deriv_bound (x : ℝ) :
    |deriv (aux_standardBumpFiniteDensity 4) x| ≤ 8 := by sorry
