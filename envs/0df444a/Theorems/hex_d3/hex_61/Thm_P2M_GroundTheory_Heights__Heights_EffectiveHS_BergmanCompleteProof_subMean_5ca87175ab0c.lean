-- Prove2me | Theorems.hex_d3.hex_61.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_subMean_5ca87175ab0c
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_subMean_5ca87175ab0c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:29:35.275176+00:00
-- url     : https://prove2.me/theorems/d361d274-773c-510d-b712-373ac9e18432
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof sub Mean 5ca87175ab0c: P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof sub Mean 5ca87175ab0c
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof sub Mean 5ca87175ab0c construction uses the P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof sub Mean 5ca87175ab0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PBergmanComplete.lean#L21-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PBergmanComplete.lean#L21-L51

import Mathlib
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsBergmanComplete
import Definitions.hex_cc.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsTopDensityChart
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_d0.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolydiscSubmean
import Definitions.hex_8c.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PBergmanComplete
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
open GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_subMean_5ca87175ab0c {H : (Fin D → ℂ) → ℂ} {z : Fin D → ℂ} {R : ℝ} (hR : 0 < R)
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall z R)) :
    ENNReal.ofReal (‖H z‖ ^ 2 * (Real.pi * R ^ 2) ^ D) ≤
      ∫⁻ y in Metric.closedBall z R, ENNReal.ofReal (‖H y‖ ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«BergmanCompleteProof».«subMean» := P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_subMean_5ca87175ab0c
