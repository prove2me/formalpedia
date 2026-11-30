-- Prove2me | Theorems.hex_4b.hex_22.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_differentiable_d016fc7966a8
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_differentiable_d016fc7966a8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:14.902053+00:00
-- url     : https://prove2.me/theorems/4b2283c0-061f-520b-8ba5-188c0bf055cb
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term differentiable d016fc7966a8: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term differentiable d016fc7966a8
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term differentiable d016fc7966a8 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends term differentiable d016fc7966a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L107-L112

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_differentiable_d016fc7966a8 (N m : ℕ) {F : (Fin P.g → ℂ) → ℂ} (hF : Differentiable ℂ F) (u v : Fin P.g → ℤ) :
    Differentiable ℂ (term P N m F u v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«term_differentiable» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_differentiable_d016fc7966a8
