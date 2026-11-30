-- Prove2me | Theorems.hex_6e.hex_1b.Thm_Auto_aux_standardBumpMultiplier_norm_le_zero
-- name    : Auto.aux_standardBumpMultiplier_norm_le_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:54:23.064958+00:00
-- url     : https://prove2.me/theorems/6e1b97cf-a017-5866-9150-8465d619b0ed
-- title:
--   Auto: aux standard Bump Multiplier norm le zero
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this sharper zeroth-order bound for the
--   polynomial multiplier leaves enough room for the two low-order Leibniz estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4171-L4184
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4171-L4184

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

theorem Auto.aux_standardBumpMultiplier_norm_le_zero (m : ℕ) (xi : ℝ) (hxi : |xi| ≤ 1) :
    ‖(2 * (Real.pi : ℂ) * Complex.I * (xi : ℂ)) ^ m‖ ≤ (2 : ℝ) ^ (3 * m) := by sorry
