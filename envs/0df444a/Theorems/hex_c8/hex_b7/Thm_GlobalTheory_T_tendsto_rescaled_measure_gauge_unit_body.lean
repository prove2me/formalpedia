-- Prove2me | Theorems.hex_c8.hex_b7.Thm_GlobalTheory_T_tendsto_rescaled_measure_gauge_unit_body
-- name    : GlobalTheory.T.tendsto_rescaled_measure_gauge_unit_body
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:01.895632+00:00
-- url     : https://prove2.me/theorems/c8b79aac-3dff-5e9b-8b2f-a2e72950e6a1
-- title:
--   T: tendsto rescaled measure gauge unit body
-- statement:
--   The T construction uses the tendsto rescaled measure gauge unit body property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoRescaledMeasureGaugeUnitBodyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoRescaledMeasureGaugeUnitBodyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoRescaledMeasureGaugeUnitBody
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_4e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoRescaledMeasureGaugeUnitBodyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_rescaled_measure_gauge_unit_body : ∀ (α V : Type) [MeasurableSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure α) [IsFiniteMeasure μ] (c : α → V) (lam : Measure V) [lam.IsAddHaarMeasure] (d : ℕ) (ρ : V → ℝ), Measurable c → Continuous ρ → (∀ v, 0 ≤ ρ v) → (∀ (s : ℝ), 0 ≤ s → ∀ v, ρ (s • v) = s * ρ v) → (∀ v, ρ v = 0 → v = 0) → Vag μ c lam d → Filter.Tendsto (fun r : ℝ => μ {g | ρ (c g) ≤ r} / ENNReal.ofReal (r ^ d)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (lam {v | ρ v ≤ 1})) := by sorry
