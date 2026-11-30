-- Prove2me | Theorems.hex_a3.hex_ff.Thm_GlobalTheory_SubringSeries_log_subst_exp_sub_one
-- name    : GlobalTheory.SubringSeries.log_subst_exp_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:18.071884+00:00
-- url     : https://prove2.me/theorems/a3ff46f2-e7ec-5112-b83a-d0ce3caf074c
-- title:
--   Subring Series: log subst exp sub one
-- statement:
--   The Subring Series construction uses the log subst exp sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L291-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L291-L307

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

theorem GlobalTheory.SubringSeries.log_subst_exp_sub_one [CharZero K] :
    (PowerSeries.log K).subst (PowerSeries.exp K - 1) = (PowerSeries.X : PowerSeries K) := by sorry
