-- Prove2me | Theorems.hex_87.hex_30.Thm_Auto_aux_standardBumpFiniteDensity_four_second_hasDerivAt
-- name    : Auto.aux_standardBumpFiniteDensity_four_second_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:48.377049+00:00
-- url     : https://prove2.me/theorems/873041f1-e1c1-46ab-a6ce-539fbfe993c0
-- title:
--   Auto: aux standard Bump Finite Density four second has Deriv At
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, this gives
--   the second derivative of the fourth finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2612-L2628
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2612-L2628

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

theorem Auto.aux_standardBumpFiniteDensity_four_second_hasDerivAt (x : ℝ) :
    HasDerivAt (deriv (aux_standardBumpFiniteDensity 4))
      ((deriv (aux_standardBumpFiniteDensity 3) (x + aux_standardBumpRadius 3) -
        deriv (aux_standardBumpFiniteDensity 3) (x - aux_standardBumpRadius 3)) /
        (2 * aux_standardBumpRadius 3)) x := by sorry
