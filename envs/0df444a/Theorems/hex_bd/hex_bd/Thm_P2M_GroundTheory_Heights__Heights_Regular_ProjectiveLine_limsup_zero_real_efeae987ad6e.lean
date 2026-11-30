-- Prove2me | Theorems.hex_bd.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_limsup_zero_real_efeae987ad6e
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_limsup_zero_real_efeae987ad6e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:19:17.976397+00:00
-- url     : https://prove2.me/theorems/bdbd2d07-8214-51f5-86da-534da1c48da2
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line limsup zero real efeae987ad6e: P2 M Ground Theory Heights  Heights Regular Projective Line limsup zero real efeae987ad6e
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line limsup zero real efeae987ad6e construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line limsup zero real efeae987ad6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L24-L28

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

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_limsup_zero_real_efeae987ad6e {α : Type*} (F : Filter α) : limsup (fun _ : α => (0 : ℝ)) F = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«limsup_zero_real» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_limsup_zero_real_efeae987ad6e
