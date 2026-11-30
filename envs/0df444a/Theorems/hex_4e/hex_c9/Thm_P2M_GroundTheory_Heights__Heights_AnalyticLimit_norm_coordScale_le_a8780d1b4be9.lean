-- Prove2me | Theorems.hex_4e.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_norm_coordScale_le_a8780d1b4be9
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_norm_coordScale_le_a8780d1b4be9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:23.723594+00:00
-- url     : https://prove2.me/theorems/4ec98f80-670a-597d-9b99-773ff99528c3
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit norm coord Scale le a8780d1b4be9: P2 M Ground Theory Heights  Heights Analytic Limit norm coord Scale le a8780d1b4be9
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit norm coord Scale le a8780d1b4be9 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit norm coord Scale le a8780d1b4be9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L46-L48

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_norm_coordScale_le_a8780d1b4be9 (i : Fin D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖coordScale i t‖ ≤ 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«norm_coordScale_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_norm_coordScale_le_a8780d1b4be9
