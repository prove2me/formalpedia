-- Prove2me | Theorems.hex_87.hex_27.Thm_GlobalTheory_AdelicU_IsRestrictedProd_euler_product
-- name    : GlobalTheory.AdelicU.IsRestrictedProd.euler_product
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:39:28.643473+00:00
-- url     : https://prove2.me/theorems/872757f1-c0e7-50c9-9796-0922122cbde4
-- title:
--   Is Restricted Prod: euler product
-- statement:
--   The Is Restricted Prod construction uses the euler product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L283-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L283-L342

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.AdelicU
open NumberField IsDedekindDomain GlobalTheory.RestrMeas

theorem GlobalTheory.AdelicU.IsRestrictedProd.euler_product {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
    [Submodule.IsLattice E L] {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)}
    {μ : Measure (GAd σ J)} (h : IsRestrictedProd σ J L μa μf μ) (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S₀, μf v (stabLoc σ J L v) = 1) :
    (∀ (fa : ∀ w, GArch σ J w → ℂ) (ff : ∀ v, GLoc σ J v → ℂ), (∀ w, Integrable (fa w) (μa w)) →
      ((∀ v ∉ S₀, ∀ y ∈ stabLoc σ J L v, ff v y = 1) →
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), S₀ ⊆ S → (∀ v ∈ S, Integrable (ff v) (μf v)) →
          IntegrableOn (fun g => (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g))
            {g | ∀ v ∉ S, proj σ J v g ∈ stabLoc σ J L v} μ ∧
          ∫ g in {g | ∀ v ∉ S, proj σ J v g ∈ stabLoc σ J L v},
              (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            (∏ w, ∫ y, fa w y ∂μa w) * ∏ v ∈ S, ∫ y, ff v y ∂μf v) ∧
      ((∀ v ∉ S₀, ff v = (stabLoc σ J L v : Set (GLoc σ J v)).indicator 1) →
        (∀ v ∈ S₀, Integrable (ff v) (μf v)) →
          Integrable (fun g => (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g)) μ ∧
          ∫ g, (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            (∏ w, ∫ y, fa w y ∂μa w) * ∏ v ∈ S₀, ∫ y, ff v y ∂μf v) ∧
      ((∀ v ∉ S₀, ∀ y ∈ stabLoc σ J L v, ff v y = 1) → (∀ v, Integrable (ff v) (μf v)) →
        (∃ C : ℝ, ∀ S : Finset (HeightOneSpectrum (𝓞 F)), S₀ ⊆ S → ∏ v ∈ S, ∫ y, ‖ff v y‖ ∂μf v ≤ C) →
          Integrable (fun g => (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g)) μ ∧
          Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 F)) =>
              (∏ w, ∫ y, fa w y ∂μa w) * ∏ v ∈ S, ∫ y, ff v y ∂μf v) atTop
            (𝓝 (∫ g, (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ)) ∧
          (Multipliable fun v => ∫ y, ff v y ∂μf v) ∧
          ∫ g, (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            (∏ w, ∫ y, fa w y ∂μa w) * ∏' v, ∫ y, ff v y ∂μf v)) ∧
    ∀ (fa : ∀ w, GArch σ J w → ℝ≥0∞) (ff : ∀ v, GLoc σ J v → ℝ≥0∞), (∀ w, AEMeasurable (fa w) (μa w)) →
      ((∀ v ∉ S₀, ∀ y ∈ stabLoc σ J L v, ff v y = 1) →
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), S₀ ⊆ S → (∀ v ∈ S, AEMeasurable (ff v) (μf v)) →
          ∫⁻ g in {g | ∀ v ∉ S, proj σ J v g ∈ stabLoc σ J L v},
              (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            (∏ w, ∫⁻ y, fa w y ∂μa w) * ∏ v ∈ S, ∫⁻ y, ff v y ∂μf v) ∧
      ((∀ v ∉ S₀, ff v = (stabLoc σ J L v : Set (GLoc σ J v)).indicator 1) →
        (∀ v ∈ S₀, AEMeasurable (ff v) (μf v)) →
          ∫⁻ g, (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            (∏ w, ∫⁻ y, fa w y ∂μa w) * ∏ v ∈ S₀, ∫⁻ y, ff v y ∂μf v) ∧
      ((∀ v ∉ S₀, ∀ y ∈ stabLoc σ J L v, ff v y = 1) → (∀ v, AEMeasurable (ff v) (μf v)) →
          ∫⁻ g, (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            ⨆ (S : Finset (HeightOneSpectrum (𝓞 F))) (_ : S₀ ⊆ S),
              (∏ w, ∫⁻ y, fa w y ∂μa w) * ∏ v ∈ S, ∫⁻ y, ff v y ∂μf v) := by sorry
