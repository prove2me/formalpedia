-- Prove2me | Theorems.hex_86.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpCutoff_a04a19ea4f96
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpCutoff_a04a19ea4f96
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:22:52.964057+00:00
-- url     : https://prove2.me/theorems/862152de-7fc1-50c6-a7c5-97a0bf92e995
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line cp Cutoff a04a19ea4f96: P2 M Ground Theory Heights  Heights Regular Projective Line cp Cutoff a04a19ea4f96
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line cp Cutoff a04a19ea4f96 construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line cp Cutoff a04a19ea4f96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L517-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L517-L530

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff
open GroundTheory.Heights₂.Heights (CP)
open ReciprocityTheory.AnForm.A (IsPsh polyMax Mollifier molli coordDiv limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsCompatChart)
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpCutoff_a04a19ea4f96 : ∃ Cη : ℝ, cpCharts.IsCutoffFamily cpEta Cη := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«cpCutoff» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpCutoff_a04a19ea4f96
