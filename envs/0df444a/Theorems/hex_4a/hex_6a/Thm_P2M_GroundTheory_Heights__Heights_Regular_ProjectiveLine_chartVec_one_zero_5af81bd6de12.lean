-- Prove2me | Theorems.hex_4a.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_chartVec_one_zero_5af81bd6de12
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_chartVec_one_zero_5af81bd6de12
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:52.492818+00:00
-- url     : https://prove2.me/theorems/4a6a8ff4-9310-54ed-b97b-f05a283f2737
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line chart Vec one zero 5af81bd6de12: P2 M Ground Theory Heights  Heights Regular Projective Line chart Vec one zero 5af81bd6de12
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line chart Vec one zero 5af81bd6de12 construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line chart Vec one zero 5af81bd6de12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L314-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L314-L315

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

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_chartVec_one_zero_5af81bd6de12 (z : Fin 1 → ℂ) : CP.chartVec 1 z 0 = z 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«chartVec_one_zero» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_chartVec_one_zero_5af81bd6de12
