-- Prove2me | Theorems.hex_5d.hex_73.Thm_Auto_aux_standardBumpFiniteDensity_four_second_deriv_eq
-- name    : Auto.aux_standardBumpFiniteDensity_four_second_deriv_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:14:55.635013+00:00
-- url     : https://prove2.me/theorems/5d73582a-ced4-5c2b-8e92-166ece9d0e7f
-- title:
--   Auto: aux standard Bump Finite Density four second deriv eq
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, identify the
--   second derivative of the fourth finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2634-L2639
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2634-L2639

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

theorem Auto.aux_standardBumpFiniteDensity_four_second_deriv_eq (x : ℝ) :
    deriv (deriv (aux_standardBumpFiniteDensity 4)) x =
      (deriv (aux_standardBumpFiniteDensity 3) (x + aux_standardBumpRadius 3) -
        deriv (aux_standardBumpFiniteDensity 3) (x - aux_standardBumpRadius 3)) /
        (2 * aux_standardBumpRadius 3) := by sorry
