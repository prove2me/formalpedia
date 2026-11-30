-- Prove2me | Theorems.hex_89.hex_ef.Thm_Auto_aux_secondGaussianQ_bound
-- name    : Auto.aux_secondGaussianQ_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:06.570554+00:00
-- url     : https://prove2.me/theorems/89ef3894-d421-51f2-a3cd-50047c7288e6
-- title:
--   Auto: aux second Gaussian Q bound
-- statement:
--   For `Auto.secondGaussianEstimate`, this removes the Fourier
--    normalization from the
--   bound for the first multiplier factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12996-L13019
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L12996-L13019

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

theorem Auto.aux_secondGaussianQ_bound (N l : ℕ) (c : ℝ) (phiHat : ℝ → ℂ)
    (mu lambda : ℝ) (hc : 0 ≤ c) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (hl : l ≤ N) (xi : ℝ) :
    ‖iteratedDeriv l (aux_secondGaussianQ phiHat mu lambda) xi‖ ≤
      2 * c * (2 * Real.pi) ^ l * C_gaussianBumpEstimate l := by sorry
