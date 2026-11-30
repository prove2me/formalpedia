-- Prove2me | Theorems.hex_53.hex_f0.Thm_Auto_aux_caseTwo_scratch_caseTwo_u0_primitive_scalar
-- name    : Auto.aux_caseTwo.scratch_caseTwo_u0_primitive_scalar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:52:12.457707+00:00
-- url     : https://prove2.me/theorems/53f0da35-663c-5e1e-b737-ab2225edcf0c
-- title:
--   aux case Two: scratch case Two u0 primitive scalar
-- statement:
--   The aux case Two construction uses the scratch case Two u0 primitive scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9531-L9632
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9531-L9632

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

theorem Auto.aux_caseTwo.scratch_caseTwo_u0_primitive_scalar
    (v₀ v₁ lam t₀ t₁ A r : ℝ) (R : ℝ → ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hratio : lam * (t₀⁻¹ + t₁⁻¹) ≤ r)
    (hR : ∀ p : ℝ, |R p| ≤ A * lam * scaledBracketBump 2 lam p)
    (hint : Integrable (fun p : ℝ =>
      scaledBracketBump 2 lam p *
        ((t₀⁻¹ + t₁⁻¹) *
          (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)))) )
    (hscalar :
      (∫ p : ℝ, scaledBracketBump 2 lam p *
        ((t₀⁻¹ + t₁⁻¹) *
          (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)))) ≤
        9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
          (t₀⁻¹ + t₁⁻¹) *
          (scaledBracketBump 2 t₀ v₀ * scaledBracketBump 2 (max lam t₁) v₁ +
            scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (max t₀ t₁) v₁ +
            scaledBracketBump 2 lam ((v₀ + v₁) / Real.sqrt 2) *
              scaledBracketBump 2 (max t₀ t₁) ((v₀ - v₁) / Real.sqrt 2))) :
    (∫ p : ℝ, |R p| *
      ((t₀⁻¹ + t₁⁻¹) *
        (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)))) ≤
      9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        (scaledBracketBump 2 t₀ v₀ * scaledBracketBump 2 (max lam t₁) v₁ +
          scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (max t₀ t₁) v₁ +
          scaledBracketBump 2 lam ((v₀ + v₁) / Real.sqrt 2) *
            scaledBracketBump 2 (max t₀ t₁) ((v₀ - v₁) / Real.sqrt 2)) := by sorry
