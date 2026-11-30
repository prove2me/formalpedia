-- Prove2me | Theorems.hex_cb.hex_86.Thm_Auto_aux_gaussianBumpEstimate_eLpNorm
-- name    : Auto.aux_gaussianBumpEstimate_eLpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:56.783315+00:00
-- url     : https://prove2.me/theorems/cb862e07-49fb-4d8c-863c-28e8995f64b6
-- title:
--   Auto: aux gaussian Bump Estimate e Lp Norm
-- statement:
--   For `Auto.gaussianBumpEstimate`, the pointwise estimate
--    gives the stated
--   `L^∞` estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10826-L10839
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10826-L10839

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

theorem Auto.aux_gaussianBumpEstimate_eLpNorm (N : ℕ) (c mu : ℝ) (phiHat : ℝ → ℂ)
    (hc : 0 ≤ c) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    eLpNorm (fun xi : ℝ => ((2 * Real.pi)⁻¹ : ℝ) ^ N •
      iteratedDeriv N (gaussianBumpQuotient mu phiHat) xi) ⊤ volume ≤
      ENNReal.ofReal (c * C_gaussianBumpEstimate N) := by sorry
