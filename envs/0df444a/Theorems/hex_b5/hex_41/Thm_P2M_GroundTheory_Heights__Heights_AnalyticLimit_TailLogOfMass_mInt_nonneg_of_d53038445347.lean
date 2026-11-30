-- Prove2me | Theorems.hex_b5.hex_41.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_mInt_nonneg_of_d53038445347
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_mInt_nonneg_of_d53038445347
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:20:59.999588+00:00
-- url     : https://prove2.me/theorems/b541fd1a-9134-5f9e-9593-e3b8081ef924
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass m Int nonneg of d53038445347: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass m Int nonneg of d53038445347
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass m Int nonneg of d53038445347 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass m Int nonneg of d53038445347 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L179-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L179-L187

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_mInt_nonneg_of_d53038445347 (hYo : IsOpen Yo) (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (hnn : ∀ i, FormNonneg A Yo (potForm th (u i)))
    (h : X → ℝ) (h0 : ∀ x, 0 ≤ h x) (hoff : ∀ x, x ∉ Yo → h x = 0) :
    0 ≤ mInt A (fun i => potForm th (u i)) h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«mInt_nonneg_of» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_mInt_nonneg_of_d53038445347
