-- Prove2me | Theorems.hex_75.hex_ee.Thm_Auto_aux_inverseFourier_iteratedDeriv
-- name    : Auto.aux_inverseFourier_iteratedDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:27.717195+00:00
-- url     : https://prove2.me/theorems/75ee8f9b-c32f-4667-b03b-11a872294616
-- title:
--   Auto: aux inverse Fourier iterated Deriv
-- statement:
--   For `Auto.smoothDecay`, this rewrites the inverse Fourier
--    transform of an iterated
--   derivative after repeated integration by parts.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L134-L148
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L134-L148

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

theorem Auto.aux_inverseFourier_iteratedDeriv (N : ℕ) (zeta : ℝ → ℂ)
    (hzeta : ContDiff ℝ N zeta)
    (hzetaInt : ∀ n : ℕ, n ≤ N → Integrable (iteratedDeriv n zeta)) (x : ℝ) :
    FourierTransformInv.fourierInv (iteratedDeriv N zeta) x =
      (-(2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))) ^ N *
        FourierTransformInv.fourierInv zeta x := by sorry
