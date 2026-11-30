-- Prove2me | Theorems.hex_81.hex_91.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_smul_ca4139fdb5ff
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_smul_ca4139fdb5ff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:55:39.398054+00:00
-- url     : https://prove2.me/theorems/8191e666-7012-5158-9896-b0d925f8d95e
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec smul ca4139fdb5ff: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec smul ca4139fdb5ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec smul ca4139fdb5ff construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends int Vec smul ca4139fdb5ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L21-L22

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_smul_ca4139fdb5ff {g : ℕ} (m : ℕ) (u : Fin g → ℤ) : intVec ((m : ℤ) • u) = (m : ℂ) • intVec u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«intVec_smul» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_smul_ca4139fdb5ff
