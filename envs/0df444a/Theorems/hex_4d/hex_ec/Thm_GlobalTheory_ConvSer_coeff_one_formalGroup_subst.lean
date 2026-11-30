-- Prove2me | Theorems.hex_4d.hex_ec.Thm_GlobalTheory_ConvSer_coeff_one_formalGroup_subst
-- name    : GlobalTheory.ConvSer.coeff_one_formalGroup_subst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:54:40.521982+00:00
-- url     : https://prove2.me/theorems/4dec46d0-7848-4da2-8c76-6a13b0e10bbc
-- title:
--   Conv Ser: coeff one formal Group subst
-- statement:
--   The Conv Ser construction uses the coeff one formal Group subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupNatMulSeriesProperties.lean#L36-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupNatMulSeriesProperties.lean#L36-L82

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer
open MvPowerSeries Finsupp

theorem GlobalTheory.ConvSer.coeff_one_formalGroup_subst {R : Type*} [CommRing R] (F : FormalGroup R)
    {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 1 (MvPowerSeries.subst (![f, g] : Fin 2 → MvPowerSeries Unit R)
      F.toPowerSeries) = PowerSeries.coeff 1 f + PowerSeries.coeff 1 g := by sorry
