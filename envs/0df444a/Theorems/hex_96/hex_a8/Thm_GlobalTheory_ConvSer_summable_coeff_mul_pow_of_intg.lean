-- Prove2me | Theorems.hex_96.hex_a8.Thm_GlobalTheory_ConvSer_summable_coeff_mul_pow_of_intg
-- name    : GlobalTheory.ConvSer.summable_coeff_mul_pow_of_intg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:21:38.742995+00:00
-- url     : https://prove2.me/theorems/96a8cde0-f2a3-52c2-8a27-53b249660a1b
-- title:
--   Conv Ser: summable coeff mul pow of intg
-- statement:
--   The Conv Ser construction uses the summable coeff mul pow of intg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsLimitPowerSeriesAgreeOnAnnulusPoints.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsLimitPowerSeriesAgreeOnAnnulusPoints.lean#L25-L29

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormCoeffIntegralPowerSeriesLeProdZerosStatement
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLimitPowerSeriesAgreeOnAnnulusPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer Filter Topology
open GlobalTheory GlobalTheory.ConvSer

theorem GlobalTheory.ConvSer.summable_coeff_mul_pow_of_intg {K : Type} [NormedField K] [CompleteSpace K]
    {f : PowerSeries K} (hf : Intg f) {x : K} (hx : ‖x‖ < 1) :
    Summable fun k : ℕ => PowerSeries.coeff k f * x ^ k := by sorry
