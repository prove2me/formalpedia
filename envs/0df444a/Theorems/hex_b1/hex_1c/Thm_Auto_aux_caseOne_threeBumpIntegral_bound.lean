-- Prove2me | Theorems.hex_b1.hex_1c.Thm_Auto_aux_caseOne_threeBumpIntegral_bound
-- name    : Auto.aux_caseOne_threeBumpIntegral_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:38:56.036936+00:00
-- url     : https://prove2.me/theorems/b11c0cb2-e0a6-54ed-ae53-3e86e9daf711
-- title:
--   Auto: aux case One three Bump Integral bound
-- statement:
--   The three-bump integral in the orientation-zero H-kernel case, before the final
--   orthogonal-coordinate splitting.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3301-L3498
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3301-L3498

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

theorem Auto.aux_caseOne_threeBumpIntegral_bound (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (ht₀lam : t₀ ≤ lam) (ht₁lam : t₁ ≤ lam) :
    (∫ p : ℝ, scaledBracketBumpReal 2 lam (w₀ + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₀ (-w₁ - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₁ (w₁ - p)) ≤
      C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + w₁) *
              scaledBracketBumpReal (3 / 2 : ℝ) t₀ w₁ +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ - w₁) *
              scaledBracketBumpReal (3 / 2 : ℝ) t₁ w₁) := by sorry
