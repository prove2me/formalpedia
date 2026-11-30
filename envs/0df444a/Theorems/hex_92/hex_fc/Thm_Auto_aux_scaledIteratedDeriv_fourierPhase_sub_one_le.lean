-- Prove2me | Theorems.hex_92.hex_fc.Thm_Auto_aux_scaledIteratedDeriv_fourierPhase_sub_one_le
-- name    : Auto.aux_scaledIteratedDeriv_fourierPhase_sub_one_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:15:39.729956+00:00
-- url     : https://prove2.me/theorems/92fc85ec-f5cb-5981-82d8-25924d586b9f
-- title:
--   Auto: aux scaled Iterated Deriv fourier Phase sub one le
-- statement:
--   For `Auto.meanValueBumpEstimate` and `meanValueBumpEstimate`,
--    this keeps the
--   `(2π)⁻¹` weight attached to every derivative of the Fourier phase difference in the
--   small-translation regime.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4907-L4975
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4907-L4975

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

theorem Auto.aux_scaledIteratedDeriv_fourierPhase_sub_one_le (k : ℕ) (xi y : ℝ)
    (hxi : |xi| ≤ 1) (hsmall : 2 * Real.pi * |y| ≤ 1) :
    (2 * Real.pi)⁻¹ ^ k *
        ‖iteratedDeriv k (fun u : ℝ => (Real.fourierChar (u * y)).1 - 1) xi‖ ≤
      (2 * Real.pi)⁻¹ ^ k * (2 * Real.pi * |y|) := by sorry
