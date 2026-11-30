-- Prove2me | Theorems.hex_9b.hex_f7.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_twoBumpIntegral_max_two
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.scratch_twoBumpIntegral_max_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:09:49.232534+00:00
-- url     : https://prove2.me/theorems/9bf7b368-8cd7-5b6e-a6b1-a61cfa7d716d
-- title:
--   Scratch Case2 Fourier: scratch two Bump Integral max two
-- statement:
--   The symmetric order-free two-bump estimate at the quadratic exponent.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8342-L8388
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8342-L8388

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier

theorem Auto.aux_caseTwo.ScratchCase2Fourier.scratch_twoBumpIntegral_max_two (x₀ x₁ s₀ s₁ : ℝ)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    (∫ p : ℝ, scaledBracketBump 2 s₀ (x₀ - p) *
      scaledBracketBump 2 s₁ (x₁ - p)) ≤
      C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max s₀ s₁) (x₀ - x₁) := by sorry
