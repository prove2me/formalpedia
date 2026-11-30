-- Prove2me | Theorems.hex_6f.hex_98.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_lintegral_target_le_72a102d0afa1
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_lintegral_target_le_72a102d0afa1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:21:03.060135+00:00
-- url     : https://prove2.me/theorems/6f981aae-e77a-593c-94d8-b53ff6e18e30
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass lintegral target le 72a102d0afa1: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass lintegral target le 72a102d0af
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass lintegral target le 72a102d0afa1 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass lintegral target le 72a102d0afa1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L88-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L88-L177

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_lintegral_target_le_72a102d0afa1 (hYo : IsOpen Yo) (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (hnn : ∀ i, FormNonneg A Yo (potForm th (u i)))
    (P : ChartPartition A) (h : X → ℝ) (h0 : ∀ x, 0 ≤ h x) (hoff : ∀ x, x ∉ Yo → h x = 0)
    (j : Fin A.n) (hm : AEMeasurable (fun y => h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y)
      (volume.restrict (A.chart j).target)) :
    ∫⁻ y in (A.chart j).target, ENNReal.ofReal (h ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y) ≤
      ∑ i, ∫⁻ z in (A.chart i).target, ENNReal.ofReal (P.χ i ((A.chart i).symm z) *
        h ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«lintegral_target_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_lintegral_target_le_72a102d0afa1
