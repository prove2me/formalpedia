-- Prove2me | Theorems.hex_ae.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_comp_le_2ae2e4a5bed8
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_comp_le_2ae2e4a5bed8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:15.211333+00:00
-- url     : https://prove2.me/theorems/ae4bafe3-a1f2-58fc-84d3-60aa9722d0d8
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS local Shell lintegral comp le 2ae2e4a5bed8: P2 M Ground Theory Heights  Heights Effective HS local Shell lintegral comp le 2ae2e4a5bed8
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS local Shell lintegral comp le 2ae2e4a5bed8 construction uses the P2 M Ground Theory Heights  Heights Effective HS local Shell lintegral comp le 2ae2e4a5bed8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L23-L37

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_comp_le_2ae2e4a5bed8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {N : Set E} {f : E → E} {f' : E → E →L[ℝ] E} (hN : MeasurableSet N)
    (hf' : ∀ z ∈ N, HasFDerivWithinAt f (f' z) N z) (hf : InjOn f N) {j : ℝ} (hj : 0 < j)
    (hJ : ∀ z ∈ N, j ≤ |(f' z).det|) (g : E → ENNReal) :
    ∫⁻ z in N, g (f z) ∂μ ≤ ENNReal.ofReal j⁻¹ * ∫⁻ u in f '' N, g u ∂μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«localShell_lintegral_comp_le» := P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_comp_le_2ae2e4a5bed8
