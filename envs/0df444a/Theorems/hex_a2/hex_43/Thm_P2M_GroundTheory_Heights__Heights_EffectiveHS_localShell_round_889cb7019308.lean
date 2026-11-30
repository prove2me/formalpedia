-- Prove2me | Theorems.hex_a2.hex_43.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_round_889cb7019308
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_round_889cb7019308
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:57:08.912909+00:00
-- url     : https://prove2.me/theorems/a243495c-1e11-46a4-80db-4fd7badda5f6
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS local Shell round 889cb7019308: P2 M Ground Theory Heights  Heights Effective HS local Shell round 889cb7019308
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS local Shell round 889cb7019308 construction uses the P2 M Ground Theory Heights  Heights Effective HS local Shell round 889cb7019308 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L126-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L126-L137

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_round_889cb7019308 (hP : ShellPolar.Statement) {D : ℕ} (hD : 1 ≤ D) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ∫⁻ u : Fin D → ℂ, (Icc a b).indicator (fun x => ENNReal.ofReal ((x ^ D)⁻¹)) (localShellSq u) =
      ENNReal.ofReal (Real.pi ^ D / ((D - 1).factorial : ℝ) * Real.log (b / a)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«localShell_round» := P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_round_889cb7019308
