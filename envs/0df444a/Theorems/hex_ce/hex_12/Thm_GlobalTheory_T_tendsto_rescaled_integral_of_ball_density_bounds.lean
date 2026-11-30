-- Prove2me | Theorems.hex_ce.hex_12.Thm_GlobalTheory_T_tendsto_rescaled_integral_of_ball_density_bounds
-- name    : GlobalTheory.T.tendsto_rescaled_integral_of_ball_density_bounds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:53:56.130295+00:00
-- url     : https://prove2.me/theorems/ce124323-815f-5f8c-85a6-e47328a44acf
-- title:
--   T: tendsto rescaled integral of ball density bounds
-- statement:
--   The T construction uses the tendsto rescaled integral of ball density bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoRescaledIntegralOfDensityOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoRescaledIntegralOfDensityOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_11.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoRescaledIntegralOfDensityOne
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_7b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoRescaledIntegralOfDensityOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_rescaled_integral_of_ball_density_bounds : ∀ (d : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsFiniteMeasure ν → (∀ κ : ℝ, 1 < κ → ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < δ → ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), ν (Metric.closedBall x r) ≤ ENNReal.ofReal κ * volume (Metric.closedBall x r) ∧ volume (Metric.closedBall x r) ≤ ENNReal.ofReal κ * ν (Metric.closedBall x r)) → ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous φ → HasCompactSupport φ → Filter.Tendsto (fun r : ℝ => (r ^ d)⁻¹ * ∫ x, φ (r⁻¹ • x) ∂ν) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x, φ x)) := by sorry
