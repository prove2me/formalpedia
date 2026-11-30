-- Prove2me | Theorems.hex_68.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_maMeasure
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.cpt_maMeasure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:04:55.261164+00:00
-- url     : https://prove2.me/theorems/68865ec9-c71f-5cbc-9687-eae893cbd1a3
-- title:
--   Giv: cpt ma Measure
-- statement:
--   The Giv construction uses the cpt ma Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L180-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L180-L194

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.cpt_maMeasure [CompactSpace X] (A : FinHolAtlas e X) (hne : Nonempty (ChartPartition A))
    (Φ : Fin e → LocPot X) {K U : Set X} (hK : IsClosed K) (hKU : K ⊆ U)
    (hc : ∀ j, ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    {G : X → ℝ} (hG : Measurable G) (hGK : ∀ x, x ∉ K → G x = 0) {B : ℝ}
    (hB : ∀ x ∈ K, |G x| ≤ B) :
    Integrable G (maMeasure A Φ) ∧ ∫ x, G x ∂maMeasure A Φ =
      ∑ j, ∫ y in cptSet A hne.some K j,
        G ((A.chart j).symm y) * max (cptW A hne.some Φ j y) 0 := by sorry
