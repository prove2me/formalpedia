-- Prove2me | Theorems.hex_ad.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_chart_tendsto
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.cpt_chart_tendsto
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:04:56.373124+00:00
-- url     : https://prove2.me/theorems/ade5f9b5-dba7-5aaf-909d-98e104be7a7d
-- title:
--   Giv: cpt chart tendsto
-- statement:
--   The Giv construction uses the cpt chart tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L229-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L229-L288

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.cpt_chart_tendsto [CompactSpace X] (A : FinHolAtlas e X) (P : ChartPartition A)
    (Φ : Fin e → LocPot X) (ΦT : ℝ → Fin e → LocPot X) {K U E : Set X} (hU : IsOpen U)
    (hK : IsCompact K) (hKc : IsClosed K) (hKU : K ⊆ U) (j : Fin A.n)
    (hc : ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    (hpot : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, IsPotential A (ΦT t i))
    (hld : TendstoUniformlyOn (fun t => locDens A (ΦT t) j) (locDens A Φ j) (𝓝[>] 0)
      (cptSet A P K j))
    {g : X → ℝ} {gT : ℝ → X → ℝ} (hgT : ∀ t, ContinuousOn (gT t) U) (hgc : ContinuousOn g U)
    (hgU : TendstoUniformlyOn gT g (𝓝[>] 0) K) (hE : MeasurableSet E) (hEK : E ⊆ K) :
    Tendsto (fun t => ∫ y in cptSet A P K j,
        E.indicator (gT t) ((A.chart j).symm y) * max (cptW A P (ΦT t) j y) 0) (𝓝[>] 0)
      (𝓝 (∫ y in cptSet A P K j,
        E.indicator g ((A.chart j).symm y) * max (cptW A P Φ j y) 0)) := by sorry
