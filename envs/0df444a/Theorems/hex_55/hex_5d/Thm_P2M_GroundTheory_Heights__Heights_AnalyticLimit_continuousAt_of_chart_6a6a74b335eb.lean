-- Prove2me | Theorems.hex_55.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousAt_of_chart_6a6a74b335eb
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousAt_of_chart_6a6a74b335eb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:43.041937+00:00
-- url     : https://prove2.me/theorems/555d497a-d7e0-5a3d-ad1e-4d520a56b757
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit continuous At of chart 6a6a74b335eb: P2 M Ground Theory Heights  Heights Analytic Limit continuous At of chart 6a6a74b335eb
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit continuous At of chart 6a6a74b335eb construction uses the P2 M Ground Theory Heights  Heights Analytic Limit continuous At of chart 6a6a74b335eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L14-L25

import Mathlib
import Definitions.hex_8e.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailLog
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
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
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection logNormSec)
variable {D : ℕ} {X : Type*} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousAt_of_chart_6a6a74b335eb {β : Type*} [TopologicalSpace β] (A : FinHolAtlas D X) {f : X → β}
    {U : Set X} (hU : IsOpen U) {z : X} (hz : z ∈ U) (j : Fin A.n) (hzj : z ∈ (A.chart j).source)
    (hf : ContinuousOn (f ∘ (A.chart j).symm) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U)) :
    ContinuousAt f z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«continuousAt_of_chart» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousAt_of_chart_6a6a74b335eb
