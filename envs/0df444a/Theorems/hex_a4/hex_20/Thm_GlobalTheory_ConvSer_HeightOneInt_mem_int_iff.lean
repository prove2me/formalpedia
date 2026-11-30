-- Prove2me | Theorems.hex_a4.hex_20.Thm_GlobalTheory_ConvSer_HeightOneInt_mem_int_iff
-- name    : GlobalTheory.ConvSer.HeightOneInt.mem_int_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:17:18.321059+00:00
-- url     : https://prove2.me/theorems/a4209af5-d280-577c-a14a-2ab87371bf5a
-- title:
--   Height One Int: mem int iff
-- statement:
--   The Height One Int construction uses the mem int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsIsoGmOfMap.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsIsoGmOfMap.lean#L17-L19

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

theorem GlobalTheory.ConvSer.HeightOneInt.mem_int_iff {p : ℕ} [Fact p.Prime] (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by sorry
