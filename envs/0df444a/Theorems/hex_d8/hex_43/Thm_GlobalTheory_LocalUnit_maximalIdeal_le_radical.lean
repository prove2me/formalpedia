-- Prove2me | Theorems.hex_d8.hex_43.Thm_GlobalTheory_LocalUnit_maximalIdeal_le_radical
-- name    : GlobalTheory.LocalUnit.maximalIdeal_le_radical
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:31.469487+00:00
-- url     : https://prove2.me/theorems/d84380a8-66df-5bb2-8ef2-658222714d40
-- title:
--   Local Unit: maximal Ideal le radical
-- statement:
--   The Local Unit construction uses the maximal Ideal le radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L187-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitsHolds.lean#L187-L197

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LePreimageOfClosedPoint
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
import Definitions.hex_94.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsHolds
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.LocalUnit
variable {O : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B]

theorem GlobalTheory.LocalUnit.maximalIdeal_le_radical [IsLocalRing O] [IsLocalRing B] [Module.Finite O B] (I : Ideal O)
    (hI : IsLocalRing.maximalIdeal O ≤ I.radical) :
    IsLocalRing.maximalIdeal B ≤ (I.map (algebraMap O B)).radical := by sorry
