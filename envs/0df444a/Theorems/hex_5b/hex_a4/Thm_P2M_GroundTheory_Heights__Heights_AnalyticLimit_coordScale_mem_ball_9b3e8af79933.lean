-- Prove2me | Theorems.hex_5b.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_mem_ball_9b3e8af79933
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_mem_ball_9b3e8af79933
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:16:42.311219+00:00
-- url     : https://prove2.me/theorems/5ba4edb4-623f-5283-ac31-9dc40c84c525
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit coord Scale mem ball 9b3e8af79933: P2 M Ground Theory Heights  Heights Analytic Limit coord Scale mem ball 9b3e8af79933
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit coord Scale mem ball 9b3e8af79933 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit coord Scale mem ball 9b3e8af79933 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L50-L56

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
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
open Metric Set Filter Topology
open scoped Interval
noncomputable section
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_mem_ball_9b3e8af79933 (i : Fin D) {p z : Fin D → ℂ} {r t : ℝ} (hp : p i = 0) (hz : z ∈ ball p r)
    (ht : t ∈ Icc (0 : ℝ) 1) : coordScale i t z ∈ ball p r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«coordScale_mem_ball» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_mem_ball_9b3e8af79933
