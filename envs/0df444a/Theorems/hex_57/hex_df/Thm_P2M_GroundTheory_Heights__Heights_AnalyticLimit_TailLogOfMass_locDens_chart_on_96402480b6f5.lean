-- Prove2me | Theorems.hex_57.hex_df.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_chart_on_96402480b6f5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_chart_on_96402480b6f5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:16:48.426138+00:00
-- url     : https://prove2.me/theorems/57df582d-9fc6-5977-bc0e-6cb12dd90df3
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass loc Dens chart on 96402480b6f5: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass loc Dens chart on 96402480b6f5
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass loc Dens chart on 96402480b6f5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass loc Dens chart on 96402480b6f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L39-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L39-L77

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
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
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X}
  {th : LocPot X} {u : Fin D → X → ℝ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_chart_on_96402480b6f5 (hYo : IsOpen Yo) (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (j k : Fin A.n) {y : Fin D → ℂ} (hy : y ∈ (A.chart j).target)
    (hyk : (A.chart j).symm y ∈ (A.chart k).source) (hyYo : (A.chart j).symm y ∈ Yo) :
    locDens A (fun i => potForm th (u i)) j y =
      locDens A (fun i => potForm th (u i)) k (A.chart k ((A.chart j).symm y)) *
        Complex.normSq (ReciprocityTheory.AnForm.A.jacC (A.chart k ∘ (A.chart j).symm) y).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«locDens_chart_on» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_chart_on_96402480b6f5
