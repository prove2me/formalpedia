-- Prove2me | Theorems.hex_5e.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_apply_90544165f5aa
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_apply_90544165f5aa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:15:26.10621+00:00
-- url     : https://prove2.me/theorems/5ea8f789-93e9-5e2e-9bf5-fda1101a5d8c
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit coord Scale apply 90544165f5aa: P2 M Ground Theory Heights  Heights Analytic Limit coord Scale apply 90544165f5aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit coord Scale apply 90544165f5aa construction uses the P2 M Ground Theory Heights  Heights Analytic Limit coord Scale apply 90544165f5aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L19-L25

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_apply_90544165f5aa (i : Fin D) (t : ℝ) (v : Fin D → ℂ) (j : Fin D) :
    coordScale i t v j = if j = i then (t : ℂ) * v i else v j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«coordScale_apply» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_coordScale_apply_90544165f5aa
