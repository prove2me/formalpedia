-- Prove2me | Theorems.hex_c6.hex_13.Thm_GlobalTheory_FlagMeas_SatModel_finrank_flagAt
-- name    : GlobalTheory.FlagMeas.SatModel.finrank_flagAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:19:18.625884+00:00
-- url     : https://prove2.me/theorems/c6134e58-eb5b-585d-a869-09288bd85111
-- title:
--   Sat Model: finrank flag At
-- statement:
--   The Sat Model construction uses the finrank flag At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsSatFlagOne.lean#L167-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsSatFlagOne.lean#L167-L177

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SatModel
open Formalism.MainNotions.S GlobalTheory.Count

theorem GlobalTheory.FlagMeas.SatModel.finrank_flagAt (I : AutInst) {a : ℕ} (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E))
    (v : InfinitePlace I.F) (i : Fin (a + 1)) :
    Module.finrank ℂ (flagAt I S v i) = Formalism.HN.rkK (S i) := by sorry
