-- Prove2me | Theorems.hex_67.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_zero_left_56d70b5e2d7c
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_zero_left_56d70b5e2d7c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:10.443652+00:00
-- url     : https://prove2.me/theorems/67a3968d-c539-5b53-8059-c2539d4494aa
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec zero left 56d70b5e2d7c: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec zero left 56d70b5e2d7c
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec zero left 56d70b5e2d7c construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec zero left 56d70b5e2d7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L37-L38

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_zero_left_56d70b5e2d7c (v : Fin P.g → ℤ) : P.latVec 0 v = intVec v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«latVec_zero_left» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_zero_left_56d70b5e2d7c
