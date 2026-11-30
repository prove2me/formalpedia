-- Prove2me | Theorems.hex_5b.hex_ba.Thm_GlobalTheory_CompanionTheory_Metric_LocTail_tailLog_on_compact_of_chart
-- name    : GlobalTheory.CompanionTheory.Metric.LocTail.tailLog_on_compact_of_chart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:30:15.793646+00:00
-- url     : https://prove2.me/theorems/5bba4e0b-5927-46fe-8f9e-656effcc02b7
-- title:
--   Loc Tail: tail Log on compact of chart
-- statement:
--   The Loc Tail construction uses the tail Log on compact of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TailLogBoundLocalIntegrable.lean#L13-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TailLogBoundLocalIntegrable.lean#L13-L86

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_0a.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailLogBoundLocalIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric GlobalTheory.CompanionTheory.Metric.LocTail

theorem GlobalTheory.CompanionTheory.Metric.LocTail.tailLog_on_compact_of_chart {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (A : FinHolAtlas e X) (Yo : Set X) (r : X → ℝ) (Φ : Fin e → LocPot X) (CE : ℝ)
    (hΦ : ∀ i, IsPotential A (Φ i)) (hr : ∀ x ∈ Yo, 1 ≤ r x)
    (hdens : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ Yo → 0 ≤ locDens A Φ j y)
    (hT : GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogBound A Yo r Φ CE)
    (j : Fin A.n) (S : Set (Fin e → ℂ)) (hSt : S ⊆ (A.chart j).target) (hSc : IsCompact S)
    (R₀ : ℝ) (hR₀ : Real.exp 1 ≤ R₀) :
    IntegrableOn (fun y => (GroundTheory.Heights₂.Heights.AnalyticLimit.tail Yo r R₀).indicator
      (fun x => Real.log (r x)) ((A.chart j).symm y) * locDens A Φ j y) S ∧
    ∫ y in S, (GroundTheory.Heights₂.Heights.AnalyticLimit.tail Yo r R₀).indicator
      (fun x => Real.log (r x)) ((A.chart j).symm y) * locDens A Φ j y ≤
      CE * Real.log R₀ ^ (e + 1) / R₀ := by sorry
