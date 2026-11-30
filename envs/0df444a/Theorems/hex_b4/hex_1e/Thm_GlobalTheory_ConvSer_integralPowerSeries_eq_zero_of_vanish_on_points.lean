-- Prove2me | Theorems.hex_b4.hex_1e.Thm_GlobalTheory_ConvSer_integralPowerSeries_eq_zero_of_vanish_on_points
-- name    : GlobalTheory.ConvSer.integralPowerSeries_eq_zero_of_vanish_on_points
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:57:46.593736+00:00
-- url     : https://prove2.me/theorems/b41eb4a8-356a-48f0-8e2b-762c78f6aec6
-- title:
--   Conv Ser: integral Power Series eq zero of vanish on points
-- statement:
--   The Conv Ser construction uses the integral Power Series eq zero of vanish on points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquares.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquares.lean#L18-L36

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_6f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesEvalTsumUnitDiscPropertiesStatement
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormCoeffIntegralPowerSeriesLeProdZerosStatement
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer

theorem GlobalTheory.ConvSer.integralPowerSeries_eq_zero_of_vanish_on_points (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (G : ℕ → Finset K) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hG : ∀ n, ∀ x ∈ G n, r ≤ ‖x‖ ∧ ‖x‖ < 1)
    (hT : Filter.Tendsto (fun n => ∏ x ∈ G n, ‖x‖) Filter.atTop (nhds 0))
    (h : PowerSeries K) (hh : Intg h) (m : ℕ)
    (hz : ∀ n, m ≤ n → ∀ x ∈ G n, ev1 h x = 0) : h = 0 := by sorry
