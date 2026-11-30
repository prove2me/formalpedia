-- Prove2me | Theorems.hex_4b.hex_9e.Thm_GlobalTheory_ConvSer_intg_iff_coeff_one_var
-- name    : GlobalTheory.ConvSer.intg_iff_coeff_one_var
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:20:59.436601+00:00
-- url     : https://prove2.me/theorems/4b9eafae-e664-446b-a89c-4766c245fe7f
-- title:
--   Conv Ser: intg iff coeff one var
-- statement:
--   The Conv Ser construction uses the intg iff coeff one var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsLimitPowerSeriesAgreeOnAnnulusPoints.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsLimitPowerSeriesAgreeOnAnnulusPoints.lean#L9-L18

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

theorem GlobalTheory.ConvSer.intg_iff_coeff_one_var {K : Type} [NormedField K] (f : PowerSeries K) :
    Intg f ↔ ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1 := by sorry
