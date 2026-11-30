-- Prove2me | Theorems.hex_60.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Giv_compact_part_integrals_tendsto
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.compact_part_integrals_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:55.939661+00:00
-- url     : https://prove2.me/theorems/6011e2c2-8b29-5041-812a-0c53f8d8cc1f
-- title:
--   Giv: compact part integrals tendsto
-- statement:
--   The Giv construction uses the compact part integrals tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L290-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L290-L324

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.compact_part_integrals_tendsto :
    ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
      [BorelSpace X] (A : FinHolAtlas e X) (U : Set X) (Φ : Fin e → LocPot X)
      (ΦT : ℝ → Fin e → LocPot X), IsOpen U →
      (∀ j, ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U)) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, IsPotential A (ΦT t i)) →
      (∀ j, ∀ K ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U, IsCompact K →
        TendstoUniformlyOn (fun t => locDens A (ΦT t) j) (locDens A Φ j) (𝓝[>] 0) K) →
      ∀ (g : X → ℝ) (gT : ℝ → X → ℝ), (∀ t, ContinuousOn (gT t) U) →
        TendstoLocallyUniformlyOn gT g (𝓝[>] 0) U →
        ∀ K E : Set X, IsCompact K → K ⊆ U → MeasurableSet E → E ⊆ K →
          maMeasure A Φ K < ⊤ ∧ IntegrableOn g K (maMeasure A Φ) ∧
            Tendsto (fun t => ∫ y in E, gT t y ∂maMeasure A (ΦT t)) (𝓝[>] 0)
              (𝓝 (∫ y in E, g y ∂maMeasure A Φ)) := by sorry
