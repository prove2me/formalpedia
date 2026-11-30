-- Prove2me | Theorems.hex_cb.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_logTail_aesm_393fb77e262b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_logTail_aesm_393fb77e262b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:32:09.556575+00:00
-- url     : https://prove2.me/theorems/cb8c9604-8fb3-5ecc-b6e1-6e47d0fc17ef
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass log Tail aesm 393fb77e262b: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass log Tail aesm 393fb77e262b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass log Tail aesm 393fb77e262b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass log Tail aesm 393fb77e262b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMass.lean#L45-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMass.lean#L45-L81

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass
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
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X} {r : X → ℝ}
  {th : LocPot X} {u : Fin D → X → ℝ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_logTail_aesm_393fb77e262b (hYo : IsOpen Yo) (hr : ContinuousOn r Yo) (R : ℝ) (hR : 0 < R)
    (k : Fin A.n) :
    AEStronglyMeasurable
      (fun y => (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart k).symm y))
      (volume.restrict (A.chart k).target) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«logTail_aesm» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_logTail_aesm_393fb77e262b
