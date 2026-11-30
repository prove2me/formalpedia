-- Prove2me | Theorems.hex_5c.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_nonneg_on_2ac9d683282f
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_nonneg_on_2ac9d683282f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:13:56.964051+00:00
-- url     : https://prove2.me/theorems/5cb06e57-e23b-4a03-b4df-6e5d69eebb9f
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass loc Dens nonneg on 2ac9d683282f: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass loc Dens nonneg on 2ac9d683282f
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass loc Dens nonneg on 2ac9d683282f construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass loc Dens nonneg on 2ac9d683282f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L30-L37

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_nonneg_on_2ac9d683282f (hYo : IsOpen Yo) (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (hnn : ∀ i, FormNonneg A Yo (potForm th (u i)))
    (j : Fin A.n) {y : Fin D → ℂ} (hy : y ∈ (A.chart j).target) (hyYo : (A.chart j).symm y ∈ Yo) :
    0 ≤ locDens A (fun i => potForm th (u i)) j y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«locDens_nonneg_on» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_locDens_nonneg_on_2ac9d683282f
