-- Prove2me | Theorems.hex_6d.hex_c4.Thm_Auto_aux_standardBumpFiniteDensity_three_deriv_lipschitz_sharp
-- name    : Auto.aux_standardBumpFiniteDensity_three_deriv_lipschitz_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:42:01.940725+00:00
-- url     : https://prove2.me/theorems/6dc41fca-7b64-43aa-abb6-f76d138e40f8
-- title:
--   Auto: aux standard Bump Finite Density three deriv lipschitz sharp
-- statement:
--   For the sharp finite-density derivative bounds used by `existsUniversalPair`, the first
--   derivative of the third density is 128-Lipschitz.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2524-L2536
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2524-L2536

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

theorem Auto.aux_standardBumpFiniteDensity_three_deriv_lipschitz_sharp (x y : ℝ) :
    |deriv (aux_standardBumpFiniteDensity 3) x -
      deriv (aux_standardBumpFiniteDensity 3) y| ≤ 128 * |x - y| := by sorry
