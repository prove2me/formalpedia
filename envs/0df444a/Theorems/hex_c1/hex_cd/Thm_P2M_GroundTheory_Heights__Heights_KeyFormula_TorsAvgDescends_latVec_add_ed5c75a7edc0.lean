-- Prove2me | Theorems.hex_c1.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_add_ed5c75a7edc0
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_add_ed5c75a7edc0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:55:46.863458+00:00
-- url     : https://prove2.me/theorems/c1cd7e1c-807d-58c8-880c-4ca3e4233063
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec add ed5c75a7edc0: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec add ed5c75a7edc0
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec add ed5c75a7edc0 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends lat Vec add ed5c75a7edc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L29-L31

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_add_ed5c75a7edc0 (u₁ v₁ u₂ v₂ : Fin P.g → ℤ) :
    P.latVec (u₁ + u₂) (v₁ + v₂) = P.latVec u₁ v₁ + P.latVec u₂ v₂ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«latVec_add» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_add_ed5c75a7edc0
