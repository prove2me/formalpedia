-- Prove2me | Theorems.hex_ce.hex_8f.Thm_GlobalTheory_T_integralMvPowerSeries_two_eq_zero_of_vanish_on_squares
-- name    : GlobalTheory.T.integralMvPowerSeries_two_eq_zero_of_vanish_on_squares
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:55:40.337301+00:00
-- url     : https://prove2.me/theorems/ce8f7ede-c45a-4b35-a229-897627ae55b6
-- title:
--   T: integral Mv Power Series two eq zero of vanish on squares
-- statement:
--   The T construction uses the integral Mv Power Series two eq zero of vanish on squares property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquaresStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquaresStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquares
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_9e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquaresStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integralMvPowerSeries_two_eq_zero_of_vanish_on_squares : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (G : ℕ → Finset K) (r : ℝ), 0 < r → r ≤ 1 → Monotone G → (∀ n, ∀ x ∈ G n, r ≤ ‖x‖ ∧ ‖x‖ < 1) → Filter.Tendsto (fun n => ∏ x ∈ G n, ‖x‖) Filter.atTop (nhds 0) → ∀ H : MvPowerSeries (Fin 2) K, Intg H → (∀ n, ∀ x ∈ G n, ∀ y ∈ G n, ev H ![x, y] = 0) → H = 0 := by sorry
