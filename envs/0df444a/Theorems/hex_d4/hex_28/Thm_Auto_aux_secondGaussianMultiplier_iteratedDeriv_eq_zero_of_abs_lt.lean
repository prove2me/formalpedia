-- Prove2me | Theorems.hex_d4.hex_28.Thm_Auto_aux_secondGaussianMultiplier_iteratedDeriv_eq_zero_of_abs_lt
-- name    : Auto.aux_secondGaussianMultiplier_iteratedDeriv_eq_zero_of_abs_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:29.261448+00:00
-- url     : https://prove2.me/theorems/d428dc72-560c-4bad-bc7e-86723014343e
-- title:
--   Auto: aux second Gaussian Multiplier iterated Deriv eq zero of abs lt
-- statement:
--   For `Auto.secondGaussianEstimate`, every iterated derivative
--    vanishes on the
--   interior plateau.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13118-L13136
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13118-L13136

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

theorem Auto.aux_secondGaussianMultiplier_iteratedDeriv_eq_zero_of_abs_lt (N : ℕ)
    (phiHat : ℝ → ℂ) (mu lambda t nu : ℝ) (hlambda0 : 0 ≤ lambda)
    (hlambda : lambda ≤ 1 / 2)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    {xi : ℝ} (hxi : |xi| < 1 / 2) :
    iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi = 0 := by sorry
