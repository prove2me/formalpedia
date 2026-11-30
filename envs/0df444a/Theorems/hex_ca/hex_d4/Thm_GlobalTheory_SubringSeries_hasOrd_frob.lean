-- Prove2me | Theorems.hex_ca.hex_d4.Thm_GlobalTheory_SubringSeries_hasOrd_frob
-- name    : GlobalTheory.SubringSeries.hasOrd_frob
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:03:07.97004+00:00
-- url     : https://prove2.me/theorems/cad4bf2e-519e-4091-ab01-2ff8ba067400
-- title:
--   Subring Series: has Ord frob
-- statement:
--   The Subring Series construction uses the has Ord frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L141-L148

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
variable {p : ℕ} {hp : p ≠ 0} {σ : K →+* K}

theorem GlobalTheory.SubringSeries.hasOrd_frob (h2 : 2 ≤ p) {F : MvPowerSeries κ K} {N : ℕ} (hN : 1 ≤ N) (h : HasOrd N F) :
    HasOrd (N + 1) (frob p hp σ κ F) := by sorry
