-- Prove2me | Theorems.hex_6a.hex_a5.Thm_GlobalTheory_smallBall_pi_weight
-- name    : GlobalTheory.smallBall_pi_weight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:39:59.657126+00:00
-- url     : https://prove2.me/theorems/6aa5db7c-9100-5d1b-8d3f-fade6533bd16
-- title:
--   Global Theory: small Ball pi weight
-- statement:
--   The Global Theory construction uses the small Ball pi weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmallBallAsymptoticsPiWeighted.lean#L109-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmallBallAsymptoticsPiWeighted.lean#L109-L138

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_b7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptoticsStatement
import Definitions.hex_02.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallBallAsymptoticsPiWeighted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory

theorem GlobalTheory.smallBall_pi_weight : ∀ (ι : Type) [Fintype ι] (X : ι → Type) [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (ν i)] (ρ : ∀ i, X i → ℝ) (d : ι → ℕ) (w : ι → ℝ), (∀ i, Measurable (ρ i)) → (∀ i x, 0 ≤ ρ i x) → (∀ i, 0 < w i) → (∀ i, Filter.Tendsto (fun r : ℝ => ν i {x | Real.sqrt (ρ i x) ≤ r} / ENNReal.ofReal (r ^ d i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d i))) 1)))) → Filter.Tendsto (fun r : ℝ => Measure.pi ν {x | Real.sqrt (∑ i, w i * ρ i (x i)) ≤ r} / ENNReal.ofReal (r ^ ∑ i, d i)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (∏ i, w i ^ (-((d i : ℝ) / 2))) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (∑ i, d i))) 1))) := by sorry
