-- Prove2me | Theorems.hex_ae.hex_23.Thm_GlobalTheory_LogMean_LogBallBd_shrink
-- name    : GlobalTheory.LogMean.LogBallBd.shrink
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:34:18.647503+00:00
-- url     : https://prove2.me/theorems/ae23f0a0-e12f-5f88-b891-706a64629494
-- title:
--   Log Ball Bd: shrink
-- statement:
--   The Log Ball Bd construction uses the shrink property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBallBd.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBallBd.lean#L16-L22

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
import Theorems.hex_73.hex_fe.Thm_GlobalTheory_ModelSum_HasModel_shrink
import Theorems.hex_c2.hex_83.Thm_GlobalTheory_SpreadGeneric_Near_shrink

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open GlobalTheory GlobalTheory.LogMean

theorem GlobalTheory.LogMean.LogBallBd.shrink {E : Type} [PseudoMetricSpace E] [MeasureSpace E] {f : E → ℝ} {x₀ : E} {k : ℕ}
    (h : LogBallBd f x₀ k) {ε : ℝ} (hε : 0 < ε) : ∃ δ C : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall x₀ δ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
        IntegrableOn f (Metric.ball x ρ) ∧ ∫ y in Metric.ball x ρ, f y ≤ C * ρ ^ k * (1 + Real.log (1 / ρ)) := by sorry
