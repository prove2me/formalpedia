-- Prove2me | Theorems.hex_52.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_cocycle_1abb6fc03a65
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_cocycle_1abb6fc03a65
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:55:41.395951+00:00
-- url     : https://prove2.me/theorems/52cca548-e38b-53fb-b5e0-cd26a22d3060
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L cocycle 1abb6fc03a65: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L cocycle 1abb6fc03a65
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L cocycle 1abb6fc03a65 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L cocycle 1abb6fc03a65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L67-L77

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_cocycle_1abb6fc03a65 (N : ℕ) (u₁ v₁ u₂ v₂ : Fin P.g → ℤ) (w : Fin P.g → ℂ) :
    P.autL N (u₁ + u₂) (v₁ + v₂) w = P.autL N u₁ v₁ (w + P.latVec u₂ v₂) * P.autL N u₂ v₂ w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«autL_cocycle» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_cocycle_1abb6fc03a65
