-- Prove2me | Theorems.hex_92.hex_19.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_eq_mInt_4667187761f2
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_eq_mInt_4667187761f2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:21:06.91081+00:00
-- url     : https://prove2.me/theorems/92192ecf-d639-5ab6-b497-c7b71916d547
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass sum lintegral eq m Int 4667187761f2: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass sum lintegral eq m Int 4667
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass sum lintegral eq m Int 4667187761f2 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass sum lintegral eq m Int 4667187761f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L189-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L189-L204

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_eq_mInt_4667187761f2 [CompactSpace X] [T2Space X] (hYo : IsOpen Yo)
    (hth : IsPotential A th) (hu : ∀ i, A.SmoothOn Yo (u i))
    (hnn : ∀ i, FormNonneg A Yo (potForm th (u i))) (h : X → ℝ) (h0 : ∀ x, 0 ≤ h x)
    (hoff : ∀ x, x ∉ Yo → h x = 0) (hI : MIntegrable A (fun i => potForm th (u i)) h) :
    ∑ i, ∫⁻ z in (A.chart i).target,
      ENNReal.ofReal ((ReciprocityTheory.AnForm.M.existsPartition A).some.χ i ((A.chart i).symm z) *
        h ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) = ENNReal.ofReal (mInt A (fun i => potForm th (u i)) h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«sum_lintegral_eq_mInt» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_eq_mInt_4667187761f2
