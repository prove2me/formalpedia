-- Prove2me | Theorems.hex_6a.hex_0d.Thm_Auto_aux_inverseFourier_iteratedDeriv_decay
-- name    : Auto.aux_inverseFourier_iteratedDeriv_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:18.242136+00:00
-- url     : https://prove2.me/theorems/6a0ddf63-2403-55a6-820f-cdbc8d21d0a3
-- title:
--   Auto: aux inverse Fourier iterated Deriv decay
-- statement:
--   For `Auto.smoothDecay`, this turns the repeated
--    integration-by-parts identity into the
--   quantitative inverse-Fourier decay estimate at any positive derivative order.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L244-L281
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L244-L281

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

theorem Auto.aux_inverseFourier_iteratedDeriv_decay (n : ℕ) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ n zeta)
    (hzetaInt : ∀ k : ℕ, k ≤ n → Integrable (iteratedDeriv k zeta))
    (x : ℝ) (hx : x ≠ 0) :
    ‖FourierTransformInv.fourierInv zeta x‖ ≤
      (2 * Real.pi)⁻¹ ^ n * |x|⁻¹ ^ n * ∫ xi : ℝ, ‖iteratedDeriv n zeta xi‖ := by sorry
