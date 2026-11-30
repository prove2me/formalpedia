-- Prove2me | Theorems.hex_6f.hex_4a.Thm_GlobalTheory_CompanionTheory_RgLineFormula_inner_formula
-- name    : GlobalTheory.CompanionTheory.RgLineFormula.inner_formula
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:02:25.809613+00:00
-- url     : https://prove2.me/theorems/6f4a56e5-6813-50c8-b3a1-5e4c85aa3468
-- title:
--   Rg Line Formula: inner formula
-- statement:
--   The Rg Line Formula construction uses the inner formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LineFormulaOfFubiniAndParabolic.lean#L31-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LineFormulaOfFubiniAndParabolic.lean#L31-L94

import Mathlib
import Definitions.hex_2c.hex_76.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_Fub2
import Definitions.hex_9e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InitialStatement
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_08.hex_39.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFormulaOfFubiniAndParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgLineFormula
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

theorem GlobalTheory.CompanionTheory.RgLineFormula.inner_formula (μM : Measure G) [SFinite μM] (S P : Set G) (a : ℝ → G) (δ : G → ℝ≥0∞) (T : G → ℝ) (ρ : ℝ)
    (ha : Measurable a) (hδ : Measurable δ) (hT : Measurable T) (hadd : ∀ s t, a (s + t) = a s * a t)
    (hinv : ∀ t, μM.map (· * a t) = μM)
    (hmod : ∀ m ∈ S, ∀ t, δ (m * a t) = δ m * ENNReal.ofReal (Real.exp (2 * ρ * t)))
    (htime : ∀ x ∈ P, ∀ t, T (x * a t) = T x + t)
    (F : G → ℝ≥0∞) (hF : Measurable F) (u : G) (hS : ∀ᵐ m ∂μM, m ∈ S) (hP : ∀ᵐ m ∂μM, u * m ∈ P) :
    ∫⁻ m, δ m * (slab (T (u * m)) * ∫⁻ t : ℝ, F (u * m * a t) * ENNReal.ofReal (Real.exp (2 * ρ * t))) ∂μM =
      ∫⁻ m, δ m * F (u * m) ∂μM := by sorry
