-- Prove2me | Theorems.hex_92.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_zero_right_99665c819814
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_zero_right_99665c819814
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:12.334898+00:00
-- url     : https://prove2.me/theorems/920c1ebb-1fa4-5b68-8839-1cd34adacc56
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec zero right 99665c819814: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec zero right 99665c819814
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec zero right 99665c819814 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec zero right 99665c819814 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L40-L41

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_zero_right_99665c819814 (u : Fin P.g → ℤ) : P.latVec u 0 = P.pt.τ *ᵥ intVec u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«latVec_zero_right» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_zero_right_99665c819814
