-- Prove2me | Theorems.hex_63.hex_49.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_dot_2cb8fbbc5734
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_dot_2cb8fbbc5734
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:11.421739+00:00
-- url     : https://prove2.me/theorems/6349499b-4271-5bc7-ab2b-4797ba2b8e90
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec dot 2cb8fbbc5734: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec dot 2cb8fbbc5734
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec dot 2cb8fbbc5734 construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec dot 2cb8fbbc5734 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L24-L25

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_dot_2cb8fbbc5734 {g : ℕ} (u v : Fin g → ℤ) : intVec u ⬝ᵥ intVec v = ((u ⬝ᵥ v : ℤ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«intVec_dot» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_dot_2cb8fbbc5734
