-- Prove2me | Theorems.hex_4e.hex_d7.Thm_Auto_aux_standardBumpFiniteDensity_four_sharp_iteratedDeriv
-- name    : Auto.aux_standardBumpFiniteDensity_four_sharp_iteratedDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:43:02.077988+00:00
-- url     : https://prove2.me/theorems/4ed7dfa0-941f-5ed3-8591-2ac69d09c016
-- title:
--   Auto: aux standard Bump Finite Density four sharp iterated Deriv
-- statement:
--   For `existsUniversalPair`, the fourth finite density has the sharp first three derivative
--   bounds required for the universal-pair profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2701-L2713
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2701-L2713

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

theorem Auto.aux_standardBumpFiniteDensity_four_sharp_iteratedDeriv (x : ℝ) :
    ‖iteratedDeriv 1 (aux_standardBumpFiniteDensity 4) x‖ ≤ 8 ∧
      ‖iteratedDeriv 2 (aux_standardBumpFiniteDensity 4) x‖ ≤ 128 ∧
        ‖iteratedDeriv 3 (aux_standardBumpFiniteDensity 4) x‖ ≤ 4096 := by sorry
