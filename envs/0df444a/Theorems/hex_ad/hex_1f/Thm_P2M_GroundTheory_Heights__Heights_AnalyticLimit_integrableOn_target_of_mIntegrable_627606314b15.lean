-- Prove2me | Theorems.hex_ad.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrableOn_target_of_mIntegrable_627606314b15
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrableOn_target_of_mIntegrable_627606314b15
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:40:52.11342+00:00
-- url     : https://prove2.me/theorems/ad1fc2e8-e581-4ae3-bfad-8771af35dd91
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit integrable On target of m Integrable 627606314b15: P2 M Ground Theory Heights  Heights Analytic Limit integrable On target of m Integrable 627606314b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit integrable On target of m Integrable 627606314b15 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit integrable On target of m Integrable 627606314b15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOnTargetOfMIntegrable.lean#L17-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOnTargetOfMIntegrable.lean#L17-L42

import Mathlib
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_8a.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOnTargetOfMIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot ChartPartition mInt MIntegrable integralWith locDens)
variable {e : ℕ} {X : Type*} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrableOn_target_of_mIntegrable_627606314b15 [CompactSpace X] (A : FinHolAtlas e X)
    (Φ : Fin e → LocPot X) (P : ChartPartition A) {g : X → ℝ} (hg : MIntegrable A Φ g)
    (j : Fin A.n) :
    IntegrableOn (fun y => P.χ j ((A.chart j).symm y) * g ((A.chart j).symm y) * locDens A Φ j y)
      (A.chart j).target := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«integrableOn_target_of_mIntegrable» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrableOn_target_of_mIntegrable_627606314b15
