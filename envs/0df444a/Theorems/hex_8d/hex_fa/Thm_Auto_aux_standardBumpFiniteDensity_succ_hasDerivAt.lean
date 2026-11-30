-- Prove2me | Theorems.hex_8d.hex_fa.Thm_Auto_aux_standardBumpFiniteDensity_succ_hasDerivAt
-- name    : Auto.aux_standardBumpFiniteDensity_succ_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:02:56.757946+00:00
-- url     : https://prove2.me/theorems/8dfaa0f1-c055-5b88-bf51-b9293a435bcd
-- title:
--   Auto: aux standard Bump Finite Density succ has Deriv At
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, this
--   identifies the first derivative after a later interval convolution.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2365-L2380
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2365-L2380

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

theorem Auto.aux_standardBumpFiniteDensity_succ_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (aux_standardBumpFiniteDensity (n + 2))
      ((aux_standardBumpFiniteDensity (n + 1) (x + aux_standardBumpRadius (n + 1)) -
        aux_standardBumpFiniteDensity (n + 1) (x - aux_standardBumpRadius (n + 1))) /
        (2 * aux_standardBumpRadius (n + 1))) x := by sorry
