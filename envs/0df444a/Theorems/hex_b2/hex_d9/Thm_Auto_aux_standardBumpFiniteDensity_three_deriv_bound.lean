-- Prove2me | Theorems.hex_b2.hex_d9.Thm_Auto_aux_standardBumpFiniteDensity_three_deriv_bound
-- name    : Auto.aux_standardBumpFiniteDensity_three_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:49.263871+00:00
-- url     : https://prove2.me/theorems/b2d90ebe-853e-4f92-8b4c-20e5f5292f5f
-- title:
--   Auto: aux standard Bump Finite Density three deriv bound
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, bound the
--   first derivative of the third finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2469-L2474
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2469-L2474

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

theorem Auto.aux_standardBumpFiniteDensity_three_deriv_bound (x : ℝ) :
    |deriv (aux_standardBumpFiniteDensity 3) x| ≤ 8 := by sorry
