-- Prove2me | Theorems.hex_4d.hex_b8.Thm_GlobalTheory_T_jetsAreBoundedMeasureMoments_of_chart_coeff_bound
-- name    : GlobalTheory.T.jetsAreBoundedMeasureMoments_of_chart_coeff_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:30:02.841187+00:00
-- url     : https://prove2.me/theorems/4db816e8-d153-4826-ba67-6e660107e48b
-- title:
--   T: jets Are Bounded Measure Moments of chart coeff bound
-- statement:
--   The T construction uses the jets Are Bounded Measure Moments of chart coeff bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetsAreBoundedMeasureMomentsOfChartCoeffBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetsAreBoundedMeasureMomentsOfChartCoeffBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_45.hex_17.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetsAreBoundedMeasureMomentsOfChartCoeffBound
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_44.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetsAreBoundedMeasureMomentsOfChartCoeffBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jetsAreBoundedMeasureMoments_of_chart_coeff_bound : ∀ (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (ω : ℂ_[q]) (G : ℂ → ℂ), Differentiable ℂ G → Bd 1 (hat ι (C ω * logS) G) → MomInt ι (fun _ : Unit => ι.symm ω) G := by sorry
