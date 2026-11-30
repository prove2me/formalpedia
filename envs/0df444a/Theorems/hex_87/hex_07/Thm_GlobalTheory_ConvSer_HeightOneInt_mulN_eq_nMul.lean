-- Prove2me | Theorems.hex_87.hex_07.Thm_GlobalTheory_ConvSer_HeightOneInt_mulN_eq_nMul
-- name    : GlobalTheory.ConvSer.HeightOneInt.mulN_eq_nMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:17:23.587272+00:00
-- url     : https://prove2.me/theorems/8707c10c-548e-5963-8da0-e95bc4b393e0
-- title:
--   Height One Int: mul N eq n Mul
-- statement:
--   The Height One Int construction uses the mul N eq n Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsIsoGmOfMap.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsIsoGmOfMap.lean#L11-L15

import Mathlib
import Definitions.hex_11.hex_2c.Def_Formalism_UnipotentAdelicQuotients_JetMomFound
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
import Definitions.hex_44.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsoMultiplicative
import Definitions.hex_8b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsIsoGmOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.HeightOneInt

theorem GlobalTheory.ConvSer.HeightOneInt.mulN_eq_nMul {R : Type} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    JetMomFound.mulN F n = nMul F n := by sorry
