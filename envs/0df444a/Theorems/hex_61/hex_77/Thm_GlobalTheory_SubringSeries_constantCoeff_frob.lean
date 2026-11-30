-- Prove2me | Theorems.hex_61.hex_77.Thm_GlobalTheory_SubringSeries_constantCoeff_frob
-- name    : GlobalTheory.SubringSeries.constantCoeff_frob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:55:07.053095+00:00
-- url     : https://prove2.me/theorems/61772b95-54cb-5adc-bbc3-8a1ffa6ccbb9
-- title:
--   Subring Series: constant Coeff frob
-- statement:
--   The Subring Series construction uses the constant Coeff frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L116-L118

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

theorem GlobalTheory.SubringSeries.constantCoeff_frob {F : MvPowerSeries κ K} (h : constantCoeff F = 0) :
    constantCoeff (frob p hp σ κ F) = 0 := by sorry
