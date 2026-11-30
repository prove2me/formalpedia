-- Prove2me | Theorems.hex_b1.hex_06.Thm_Auto_aux_standardBumpFiniteDensity_two_deriv_lipschitz
-- name    : Auto.aux_standardBumpFiniteDensity_two_deriv_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:39.423912+00:00
-- url     : https://prove2.me/theorems/b106c158-dc32-4156-a73a-831c318db22e
-- title:
--   Auto: aux standard Bump Finite Density two deriv lipschitz
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, the first
--   derivative of the second density is 128-Lipschitz.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2425-L2434
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2425-L2434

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

theorem Auto.aux_standardBumpFiniteDensity_two_deriv_lipschitz (x y : ℝ) :
    |deriv (aux_standardBumpFiniteDensity 2) x -
      deriv (aux_standardBumpFiniteDensity 2) y| ≤ 128 * |x - y| := by sorry
