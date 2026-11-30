-- Prove2me | Theorems.hex_83.hex_7e.Thm_GlobalTheory_FlagMeas_SatModel_isIsoFlag_flagAt
-- name    : GlobalTheory.FlagMeas.SatModel.isIsoFlag_flagAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:37:44.03067+00:00
-- url     : https://prove2.me/theorems/837e9445-bea8-59f5-998c-db67c97a4bdb
-- title:
--   Sat Model: is Iso Flag flag At
-- statement:
--   The Sat Model construction uses the is Iso Flag flag At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsSatFlagOne.lean#L179-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsSatFlagOne.lean#L179-L209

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

theorem GlobalTheory.FlagMeas.SatModel.isIsoFlag_flagAt (I : AutInst) (Λ : Submodule (𝓞 I.E) (Fin I.n → I.E)) {a : ℕ} (j : Fin a → ℕ)
    (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)) (h : IsSatFlag I Λ j S) (v : InfinitePlace I.F) :
    IsIsoFlag (I.ε v) j (flagAt I S v) := by sorry
