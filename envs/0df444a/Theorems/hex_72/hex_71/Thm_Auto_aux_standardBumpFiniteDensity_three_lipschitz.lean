-- Prove2me | Theorems.hex_72.hex_71.Thm_Auto_aux_standardBumpFiniteDensity_three_lipschitz
-- name    : Auto.aux_standardBumpFiniteDensity_three_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:53.886761+00:00
-- url     : https://prove2.me/theorems/7271786d-a1d8-4739-828d-6f737f33eb9e
-- title:
--   Auto: aux standard Bump Finite Density three lipschitz
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, the third
--   finite density is eight-Lipschitz.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2557-L2569
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2557-L2569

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

theorem Auto.aux_standardBumpFiniteDensity_three_lipschitz (x y : ℝ) :
    |aux_standardBumpFiniteDensity 3 x - aux_standardBumpFiniteDensity 3 y| ≤
      8 * |x - y| := by sorry
