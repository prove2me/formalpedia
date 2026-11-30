-- Prove2me | Theorems.hex_84.hex_ee.Thm_GlobalTheory_ConvSer_HeightOneInt_htOneIsGm
-- name    : GlobalTheory.ConvSer.HeightOneInt.htOneIsGm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:42:13.607947+00:00
-- url     : https://prove2.me/theorems/84ee5080-8a09-59c3-8c2a-91ac392eb6d4
-- title:
--   Height One Int: ht One Is Gm
-- statement:
--   The Height One Int construction uses the ht One Is Gm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsIsoGmOfMap.lean#L56-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsIsoGmOfMap.lean#L56-L92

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

theorem GlobalTheory.ConvSer.HeightOneInt.htOneIsGm : JetMomFound.HtOneIsGm := by sorry
