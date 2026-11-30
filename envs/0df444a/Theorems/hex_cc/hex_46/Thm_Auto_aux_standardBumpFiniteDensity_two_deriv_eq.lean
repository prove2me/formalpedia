-- Prove2me | Theorems.hex_cc.hex_46.Thm_Auto_aux_standardBumpFiniteDensity_two_deriv_eq
-- name    : Auto.aux_standardBumpFiniteDensity_two_deriv_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:56.861539+00:00
-- url     : https://prove2.me/theorems/cc4644d6-d1b3-5525-ae86-529ab15b09ed
-- title:
--   Auto: aux standard Bump Finite Density two deriv eq
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, the second
--   finite density has the indicated derivative formula.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2403-L2408
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2403-L2408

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

theorem Auto.aux_standardBumpFiniteDensity_two_deriv_eq (x : ℝ) :
    deriv (aux_standardBumpFiniteDensity 2) x =
      (aux_standardBumpFiniteDensity 1 (x + aux_standardBumpRadius 1) -
        aux_standardBumpFiniteDensity 1 (x - aux_standardBumpRadius 1)) /
        (2 * aux_standardBumpRadius 1) := by sorry
