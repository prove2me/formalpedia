-- Prove2me | Theorems.hex_70.hex_e2.Thm_Auto_aux_gaussianBumpEstimate_pointwise
-- name    : Auto.aux_gaussianBumpEstimate_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:01:33.963033+00:00
-- url     : https://prove2.me/theorems/70e266b9-3d9e-5b58-9313-eaefe219d70d
-- title:
--   Auto: aux gaussian Bump Estimate pointwise
-- statement:
--   For `Auto.gaussianBumpEstimate`, this is the pointwise
--    Leibniz bound for the
--   Gaussian bump quotient.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10721-L10819
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10721-L10819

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

theorem Auto.aux_gaussianBumpEstimate_pointwise (N : ℕ) (c mu : ℝ) (phiHat : ℝ → ℂ)
    (hc : 0 ≤ c) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (xi : ℝ) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ N *
        ‖iteratedDeriv N (gaussianBumpQuotient mu phiHat) xi‖ ≤
      c * C_gaussianBumpEstimate N := by sorry
