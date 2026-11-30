-- Prove2me | Theorems.hex_d5.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cp_hypotheses_5900c68ef32f
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cp_hypotheses_5900c68ef32f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:25:53.743522+00:00
-- url     : https://prove2.me/theorems/d5aeb57d-5137-5753-941e-1f6bdc058fe3
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line cp hypotheses 5900c68ef32f: P2 M Ground Theory Heights  Heights Regular Projective Line cp hypotheses 5900c68ef32f
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line cp hypotheses 5900c68ef32f construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line cp hypotheses 5900c68ef32f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L565-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L565-L569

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

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cp_hypotheses_5900c68ef32f : CompactSpace (CP 1) ∧ T2Space (CP 1) ∧ Nonempty (RegChartData cpAtlas) ∧
    Nonempty (BoundedPshData cpAtlas) ∧ Nonempty (Mollifier 1) ∧
    ∃ Cη : ℝ, cpReg.IsCutoffFamily cpEta Cη := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«cp_hypotheses» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cp_hypotheses_5900c68ef32f
