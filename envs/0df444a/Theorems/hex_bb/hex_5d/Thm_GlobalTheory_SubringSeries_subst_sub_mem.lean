-- Prove2me | Theorems.hex_bb.hex_5d.Thm_GlobalTheory_SubringSeries_subst_sub_mem
-- name    : GlobalTheory.SubringSeries.subst_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:13:08.43655+00:00
-- url     : https://prove2.me/theorems/bb5dfafd-5e5c-5559-8647-9ed7df4f7422
-- title:
--   Subring Series: subst sub mem
-- statement:
--   The Subring Series construction uses the subst sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L50-L60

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

theorem GlobalTheory.SubringSeries.subst_sub_mem {ι : Type} {a b : ι → MvPowerSeries κ K} (ha : HasSubst a) (hb : HasSubst b)
    (E : MvPowerSeries ι K) (c : K)
    (h : ∀ d : ι →₀ ℕ, C (c * coeff d E) * ((d.prod fun s e => a s ^ e) - d.prod fun s e => b s ^ e) ∈ intS A κ) :
    C c * (subst a E - subst b E) ∈ intS A κ := by sorry
