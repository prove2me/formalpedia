-- Prove2me | Theorems.hex_73.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ratio_le_of_nonpos_4a8092e9406d
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ratio_le_of_nonpos_4a8092e9406d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:10:02.774517+00:00
-- url     : https://prove2.me/theorems/733e393b-e8c2-4d77-ab30-f2ed60bef633
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S ratio le of nonpos 4a8092e9406d: P2 M Ground Theory Heights  Heights Effective HS Division Near S ratio le of nonpos 4a8092e9406d
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S ratio le of nonpos 4a8092e9406d construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S ratio le of nonpos 4a8092e9406d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSDensity.lean#L66-L74

import Mathlib
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Definitions.hex_f3.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ratio_le_of_nonpos_4a8092e9406d (t S E r : ℝ) (ht : t + 1 ≤ 0) (hE : 0 < E) (hS : 0 ≤ S)
    (hr : 0 ≤ r) (hSE : S ≤ r * E) :
    S ^ (-(t + 1)) * E ^ (t + 1) ≤ r ^ (-(t + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«ratio_le_of_nonpos» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ratio_le_of_nonpos_4a8092e9406d
