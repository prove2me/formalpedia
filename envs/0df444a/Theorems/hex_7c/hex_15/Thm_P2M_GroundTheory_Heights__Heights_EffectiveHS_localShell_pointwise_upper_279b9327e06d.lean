-- Prove2me | Theorems.hex_7c.hex_15.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_upper_279b9327e06d
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_upper_279b9327e06d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:56:15.188139+00:00
-- url     : https://prove2.me/theorems/7c1570dd-1c57-5550-a2b0-8dd4b9d47b6f
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS local Shell pointwise upper 279b9327e06d: P2 M Ground Theory Heights  Heights Effective HS local Shell pointwise upper 279b9327e06d
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS local Shell pointwise upper 279b9327e06d construction uses the P2 M Ground Theory Heights  Heights Effective HS local Shell pointwise upper 279b9327e06d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L68-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PLocalShell.lean#L68-L96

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_upper_279b9327e06d (D : ℕ) {F σ q ε F₀ σ₀ τ : ℝ} (hF : 0 ≤ F) (hF' : F ≤ F₀ + τ)
    (hσl : 0 < σ₀ - τ) (hσ1 : σ₀ - τ ≤ σ) (hσ2 : σ ≤ σ₀ + τ) (hq : 0 ≤ q) (hε : 0 < ε) :
    ENNReal.ofReal (F * ((q * σ) ^ D)⁻¹ * extShell ε (q * σ)) ≤
      ENNReal.ofReal ((F₀ + τ) * ((σ₀ - τ) ^ D)⁻¹) *
        (Icc (ε ^ 2 / (2 * (σ₀ + τ))) (ε ^ 2 / (σ₀ - τ))).indicator
          (fun x => ENNReal.ofReal ((x ^ D)⁻¹)) q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«localShell_pointwise_upper» := P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_pointwise_upper_279b9327e06d
