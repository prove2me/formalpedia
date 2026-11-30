-- Prove2me | Theorems.hex_73.hex_ce.Thm_GlobalTheory_ConvSer_norm_coeff_le_prod_zeros
-- name    : GlobalTheory.ConvSer.norm_coeff_le_prod_zeros
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:59:18.898799+00:00
-- url     : https://prove2.me/theorems/73ced3f2-e79e-44e8-881a-e4853f558131
-- title:
--   Conv Ser: norm coeff le prod zeros
-- statement:
--   The Conv Ser construction uses the norm coeff le prod zeros property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormCoeffIntegralPowerSeriesLeProdZeros.lean#L131-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormCoeffIntegralPowerSeriesLeProdZeros.lean#L131-L139

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_04.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormCoeffIntegralPowerSeriesLeProdZeros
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

theorem GlobalTheory.ConvSer.norm_coeff_le_prod_zeros : ∀ (K : Type) [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (h : PowerSeries K) (S : Finset K),
    _root_.GlobalTheory.ConvSer.Intg h → (∀ x ∈ S, ‖x‖ < 1 ∧ _root_.GlobalTheory.ConvSer.ev1 h x = 0) →
    (∀ r : ℝ, 0 < r → r ≤ 1 → (∀ x ∈ S, r ≤ ‖x‖) → ∀ k, ‖PowerSeries.coeff k h‖ * r ^ k ≤
      ∏ x ∈ S, ‖x‖) ∧ (‖PowerSeries.coeff S.card h‖ = 1 → (∀ k < S.card,
      ‖PowerSeries.coeff k h‖ < 1) → ∏ x ∈ S, ‖x‖ = ‖PowerSeries.coeff 0 h‖) := by sorry
