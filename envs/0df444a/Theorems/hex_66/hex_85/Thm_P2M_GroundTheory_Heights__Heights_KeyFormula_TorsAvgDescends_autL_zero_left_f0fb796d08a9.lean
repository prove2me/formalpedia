-- Prove2me | Theorems.hex_66.hex_85.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_left_f0fb796d08a9
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_left_f0fb796d08a9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:10.02044+00:00
-- url     : https://prove2.me/theorems/6685bb19-ae31-5266-adec-64c42ff83231
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L zero left f0fb796d08a9: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L zero left f0fb796d08a9
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L zero left f0fb796d08a9 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends aut L zero left f0fb796d08a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L43-L45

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_left_f0fb796d08a9 (N : ℕ) (v : Fin P.g → ℤ) (w : Fin P.g → ℂ) :
    P.autL N 0 v w = perFactor P.ch N v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«autL_zero_left» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_left_f0fb796d08a9
