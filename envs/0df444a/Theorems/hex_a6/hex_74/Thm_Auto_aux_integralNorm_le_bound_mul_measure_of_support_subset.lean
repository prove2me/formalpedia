-- Prove2me | Theorems.hex_a6.hex_74.Thm_Auto_aux_integralNorm_le_bound_mul_measure_of_support_subset
-- name    : Auto.aux_integralNorm_le_bound_mul_measure_of_support_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:51:15.991258+00:00
-- url     : https://prove2.me/theorems/a674aa30-5174-403c-8089-4e8ccaee54e9
-- title:
--   Auto: aux integral Norm le bound mul measure of support subset
-- statement:
--   For `Auto.smoothDecay2`, this bounds the integral of a bounded
--    function by the
--   measure of any finite-measure set containing its support.  It is used in
--   `smoothDecay2` to pass from the $L^1$ estimates of `smoothDecay` to the stated
--   supremum estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4055-L4077
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4055-L4077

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

theorem Auto.aux_integralNorm_le_bound_mul_measure_of_support_subset
    {f : ℝ → ℂ} {s : Set ℝ} (hs : Function.support f ⊆ s)
    (hsfin : volume s < ⊤) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, ‖f x‖) ≤ B * (volume s).toReal := by sorry
