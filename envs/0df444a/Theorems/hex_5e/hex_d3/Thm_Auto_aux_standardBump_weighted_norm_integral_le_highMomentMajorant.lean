-- Prove2me | Theorems.hex_5e.hex_d3.Thm_Auto_aux_standardBump_weighted_norm_integral_le_highMomentMajorant
-- name    : Auto.aux_standardBump_weighted_norm_integral_le_highMomentMajorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:46:36.297871+00:00
-- url     : https://prove2.me/theorems/5ed340eb-094d-49e8-8544-e17fa83c1a69
-- title:
--   Auto: aux standard Bump weighted norm integral le high Moment Majorant
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this integrates the sharp high-order
--   polynomial-moment majorant for the standard bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3457-L3473
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3457-L3473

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

theorem Auto.aux_standardBump_weighted_norm_integral_le_highMomentMajorant (N : ℕ) :
    ∫ x : ℝ, |x| ^ N * ‖(standardBump x : ℂ)‖ ≤
      (3 * (2 : ℝ) ^ (N * (N + 1) / 2 + 2 * (N + 1))) * Real.pi := by sorry
