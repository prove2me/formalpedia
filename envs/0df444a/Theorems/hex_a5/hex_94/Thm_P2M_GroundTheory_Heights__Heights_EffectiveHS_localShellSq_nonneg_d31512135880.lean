-- Prove2me | Theorems.hex_a5.hex_94.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShellSq_nonneg_d31512135880
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_localShellSq_nonneg_d31512135880
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:23.417364+00:00
-- url     : https://prove2.me/theorems/a59450fd-9e7a-55b2-9def-9210a15af3fe
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS local Shell Sq nonneg d31512135880: P2 M Ground Theory Heights  Heights Effective HS local Shell Sq nonneg d31512135880
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS local Shell Sq nonneg d31512135880 construction uses the P2 M Ground Theory Heights  Heights Effective HS local Shell Sq nonneg d31512135880 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L59-L60

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell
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
open MeasureTheory Set Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_localShellSq_nonneg_d31512135880 {D : ℕ} (u : Fin D → ℂ) : 0 ≤ localShellSq u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«localShellSq_nonneg» := P2M_GroundTheory_Heights__Heights_EffectiveHS_localShellSq_nonneg_d31512135880
