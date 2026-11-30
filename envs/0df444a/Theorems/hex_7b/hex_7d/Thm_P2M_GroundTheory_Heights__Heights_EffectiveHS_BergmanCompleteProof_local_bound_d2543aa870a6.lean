-- Prove2me | Theorems.hex_7b.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_local_bound_d2543aa870a6
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_local_bound_d2543aa870a6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:30:30.663132+00:00
-- url     : https://prove2.me/theorems/7b7df4fa-de0d-4b83-98ad-f946201107f2
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof local bound d2543aa870a6: P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof local bound d2543aa870a6
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof local bound d2543aa870a6 construction uses the P2 M Ground Theory Heights  Heights Effective HS Bergman Complete Proof local bound d2543aa870a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PBergmanComplete.lean#L63-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PBergmanComplete.lean#L63-L120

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_local_bound_d2543aa870a6 (hD : TopDensityChart.Statement) (A : FinHolAtlas D U)
    (L₂ L : HolLineBundle A) (m : ℕ) (ψ : Fin A.n → U → ℝ)
    (hψc : ∀ k, ContinuousOn (ψ k ∘ (A.chart k).symm) (A.chart k).target)
    (hψ : ∀ k l, ∀ x ∈ (A.chart k).source ∩ (A.chart l).source,
      ψ k x = ψ l x + Real.log (‖L₂.g k l x * L.g k l x ^ m‖ ^ 2))
    (c : Fin A.n) (y₀ : Fin D → ℂ) (hy₀ : y₀ ∈ (A.chart c).target) :
    ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ H ∈ topSections A L₂ L m, ∀ z ∈ Metric.closedBall y₀ R,
      ENNReal.ofReal (‖H c ((A.chart c).symm z)‖ ^ 2) ≤ C * topNormSq A ψ H := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«BergmanCompleteProof».«local_bound» := P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_local_bound_d2543aa870a6
