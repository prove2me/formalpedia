-- Prove2me | Theorems.hex_7a.hex_0f.Thm_Auto_aux_standardBumpFiniteDensity_three_second_hasDerivAt
-- name    : Auto.aux_standardBumpFiniteDensity_three_second_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:57.874056+00:00
-- url     : https://prove2.me/theorems/7a0f10d5-2726-58fe-be31-9a55df6cf797
-- title:
--   Auto: aux standard Bump Finite Density three second has Deriv At
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, this gives
--   the second derivative of the third finite density.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2480-L2496
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2480-L2496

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

theorem Auto.aux_standardBumpFiniteDensity_three_second_hasDerivAt (x : ℝ) :
    HasDerivAt (deriv (aux_standardBumpFiniteDensity 3))
      ((deriv (aux_standardBumpFiniteDensity 2) (x + aux_standardBumpRadius 2) -
        deriv (aux_standardBumpFiniteDensity 2) (x - aux_standardBumpRadius 2)) /
        (2 * aux_standardBumpRadius 2)) x := by sorry
