-- Prove2me | Theorems.hex_85.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_right_c12cb22f9dc4
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_right_c12cb22f9dc4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:52.016133+00:00
-- url     : https://prove2.me/theorems/85f7eeb8-e0b9-47be-a1f9-9cc25406f888
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L zero right c12cb22f9dc4: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L zero right c12cb22f9dc4
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L zero right c12cb22f9dc4 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L zero right c12cb22f9dc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L47-L49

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_right_c12cb22f9dc4 (N : ℕ) (u : Fin P.g → ℤ) (w : Fin P.g → ℂ) :
    P.autL N u 0 w = autFactor P.pt P.ch N u w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«autL_zero_right» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_right_c12cb22f9dc4
