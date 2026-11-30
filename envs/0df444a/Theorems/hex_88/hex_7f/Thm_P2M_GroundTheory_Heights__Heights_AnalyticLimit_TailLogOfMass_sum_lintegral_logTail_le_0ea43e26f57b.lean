-- Prove2me | Theorems.hex_88.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_logTail_le_0ea43e26f57b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_logTail_le_0ea43e26f57b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:31:59.225228+00:00
-- url     : https://prove2.me/theorems/887f2266-2565-5a9a-aa2c-6e23eb563a49
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass sum lintegral log Tail le 0ea43e26f57b: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass sum lintegral log Tail l
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass sum lintegral log Tail le 0ea43e26f57b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass sum lintegral log Tail le 0ea43e26f57b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMass.lean#L103-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMass.lean#L103-L214

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass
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
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X} {r : X → ℝ}
  {th : LocPot X} {u : Fin D → X → ℝ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_logTail_le_0ea43e26f57b [CompactSpace X] [T2Space X] (hYo : IsOpen Yo)
    (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (hnn : ∀ i, FormNonneg A Yo (potForm th (u i)))
    {CE : ℝ} (hCE : 0 ≤ CE) (hT : TailMassBound A Yo r (fun i => potForm th (u i)) CE) (R : ℝ) (hR : Real.exp 1 ≤ R) :
    ∑ i, ∫⁻ z in (A.chart i).target, ENNReal.ofReal ((ReciprocityTheory.AnForm.M.existsPartition A).some.χ i ((A.chart i).symm z) *
      (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) ≤
      ENNReal.ofReal (shellConst D * CE * Real.log R ^ (D + 1) / R) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«sum_lintegral_logTail_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_logTail_le_0ea43e26f57b
