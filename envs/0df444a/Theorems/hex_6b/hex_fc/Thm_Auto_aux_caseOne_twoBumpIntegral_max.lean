-- Prove2me | Theorems.hex_6b.hex_fc.Thm_Auto_aux_caseOne_twoBumpIntegral_max
-- name    : Auto.aux_caseOne_twoBumpIntegral_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:36:11.036897+00:00
-- url     : https://prove2.me/theorems/6bfcb0cd-cb4e-59d6-bb55-2f32453ed6f1
-- title:
--   Auto: aux case One two Bump Integral max
-- statement:
--   A two-bump integral with the larger of the two scales chosen as output scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3074-L3107
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3074-L3107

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

theorem Auto.aux_caseOne_twoBumpIntegral_max (x₀ x₁ t₀ t₁ : ℝ)
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t₀ (x₀ - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₁ (x₁ - p)) ≤
      C_twoBumpEstimate (3 / 2) (3 / 2) *
        scaledBracketBumpReal (3 / 2 : ℝ) (max t₀ t₁) (x₀ - x₁) := by sorry
