-- Prove2me | Theorems.hex_4c.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_tendsto_of_param_sandwich_16da0c725d90
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_tendsto_of_param_sandwich_16da0c725d90
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:56:17.088556+00:00
-- url     : https://prove2.me/theorems/4cf3e988-dea3-5462-a772-3e855f95b0a3
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS local Shell tendsto of param sandwich 16da0c725d90: P2 M Ground Theory Heights  Heights Effective HS local Shell tendsto of param sandwich 16da0c725d90
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS local Shell tendsto of param sandwich 16da0c725d90 construction uses the P2 M Ground Theory Heights  Heights Effective HS local Shell tendsto of param sandwich 16da0c725d90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L12-L21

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_tendsto_of_param_sandwich_16da0c725d90 {α : Type*} {l : Filter α} {I : α → ENNReal}
    {lo hi : ℝ → ENNReal} {L : ENNReal} (hlo : Tendsto lo (𝓝[>] 0) (𝓝 L))
    (hhi : Tendsto hi (𝓝[>] 0) (𝓝 L))
    (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᶠ x in l, lo τ ≤ I x ∧ I x ≤ hi τ) : Tendsto I l (𝓝 L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«localShell_tendsto_of_param_sandwich» := P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_tendsto_of_param_sandwich_16da0c725d90
