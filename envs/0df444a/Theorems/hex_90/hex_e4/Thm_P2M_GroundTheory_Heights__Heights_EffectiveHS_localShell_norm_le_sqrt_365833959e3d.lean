-- Prove2me | Theorems.hex_90.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_norm_le_sqrt_365833959e3d
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_norm_le_sqrt_365833959e3d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:17.464271+00:00
-- url     : https://prove2.me/theorems/90e4e51f-0333-5f6d-9cba-b3d7a60980d7
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS local Shell norm le sqrt 365833959e3d: P2 M Ground Theory Heights  Heights Effective HS local Shell norm le sqrt 365833959e3d
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS local Shell norm le sqrt 365833959e3d construction uses the P2 M Ground Theory Heights  Heights Effective HS local Shell norm le sqrt 365833959e3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L62-L66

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_norm_le_sqrt_365833959e3d {D : ℕ} (u : Fin D → ℂ) : ‖u‖ ≤ Real.sqrt (localShellSq u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«localShell_norm_le_sqrt» := P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_norm_le_sqrt_365833959e3d
