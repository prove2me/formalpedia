-- Prove2me | Theorems.hex_d9.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cp_glueRegularised_hyp_a97bbbf0d2d5
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cp_glueRegularised_hyp_a97bbbf0d2d5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:51.298219+00:00
-- url     : https://prove2.me/theorems/d97dc0ed-ca84-5ed5-a1c6-15c8efb34606
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line cp glue Regularised hyp a97bbbf0d2d5: P2 M Ground Theory Heights  Heights Regular Projective Line cp glue Regularised hyp a97bbbf0d2d5
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line cp glue Regularised hyp a97bbbf0d2d5 construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line cp glue Regularised hyp a97bbbf0d2d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L547-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L547-L563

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

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cp_glueRegularised_hyp_a97bbbf0d2d5 : ∃ (ρ : Mollifier 1) (Cη : ℝ),
    cpReg.IsCutoffFamily cpEta Cη ∧ (0 : ℝ) < 1 / 16 ∧ (0 : ℝ) < 1 ∧
    (∀ j, ∀ x ∈ closure (cpReg.mid j), closedBall (cpReg.chart j x) (1 / 16) ⊆ (cpReg.chart j).target) ∧
    (∀ j k, ∀ x ∈ cpReg.mid j ∩ cpReg.mid k,
      |cpReg.phReg ρ 0 (1 / 16) j x - cpReg.phReg ρ 0 (1 / 16) k x| ≤ 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«cp_glueRegularised_hyp» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cp_glueRegularised_hyp_a97bbbf0d2d5
