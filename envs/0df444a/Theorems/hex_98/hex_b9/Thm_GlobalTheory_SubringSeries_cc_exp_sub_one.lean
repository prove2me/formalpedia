-- Prove2me | Theorems.hex_98.hex_b9.Thm_GlobalTheory_SubringSeries_cc_exp_sub_one
-- name    : GlobalTheory.SubringSeries.cc_exp_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:55:27.84886+00:00
-- url     : https://prove2.me/theorems/98b9b8ab-8891-4108-b1a9-84fd254df93c
-- title:
--   Subring Series: cc exp sub one
-- statement:
--   The Subring Series construction uses the cc exp sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L287-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L287-L289

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}

theorem GlobalTheory.SubringSeries.cc_exp_sub_one [CharZero K] : constantCoeff (PowerSeries.exp K - 1) = 0 := by sorry
