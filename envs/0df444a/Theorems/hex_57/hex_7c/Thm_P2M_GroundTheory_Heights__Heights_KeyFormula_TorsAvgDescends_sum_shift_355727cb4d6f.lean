-- Prove2me | Theorems.hex_57.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_sum_shift_355727cb4d6f
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_sum_shift_355727cb4d6f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:14.429746+00:00
-- url     : https://prove2.me/theorems/577c9158-09d2-5e7c-ac00-87cb36a476ea
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends sum shift 355727cb4d6f: P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends sum shift 355727cb4d6f
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends sum shift 355727cb4d6f construction uses the P2 M Ground Theory Heights  Heights Key Formula Tors Avg Descends sum shift 355727cb4d6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L142-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean#L142-L170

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

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_sum_shift_355727cb4d6f {g m : ℕ} (hm : 0 < m) (H : (Fin g → ℤ) → ℂ)
    (hH : ∀ x k, H (x + (m : ℤ) • k) = H x) (s : Fin g → ℤ) :
    ∑ u : Fin g → Fin m, H (torsIdx u + s) = ∑ u : Fin g → Fin m, H (torsIdx u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«TorsAvgDescends».«sum_shift» := P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_sum_shift_355727cb4d6f
