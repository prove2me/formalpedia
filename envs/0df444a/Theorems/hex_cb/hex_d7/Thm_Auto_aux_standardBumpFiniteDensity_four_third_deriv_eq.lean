-- Prove2me | Theorems.hex_cb.hex_d7.Thm_Auto_aux_standardBumpFiniteDensity_four_third_deriv_eq
-- name    : Auto.aux_standardBumpFiniteDensity_four_third_deriv_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:01.356958+00:00
-- url     : https://prove2.me/theorems/cbd74fb6-ad72-4a3d-b4f4-d3667b9cd90b
-- title:
--   Auto: aux standard Bump Finite Density four third deriv eq
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, identify the
--   third derivative of the fourth finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2679-L2684
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2679-L2684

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

theorem Auto.aux_standardBumpFiniteDensity_four_third_deriv_eq (x : ℝ) :
    deriv (deriv (deriv (aux_standardBumpFiniteDensity 4))) x =
      (deriv (deriv (aux_standardBumpFiniteDensity 3)) (x + aux_standardBumpRadius 3) -
        deriv (deriv (aux_standardBumpFiniteDensity 3)) (x - aux_standardBumpRadius 3)) /
        (2 * aux_standardBumpRadius 3) := by sorry
