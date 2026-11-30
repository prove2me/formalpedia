-- Prove2me | Theorems.hex_76.hex_df.Thm_GlobalTheory_SubringSeries_psubst_mem
-- name    : GlobalTheory.SubringSeries.psubst_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:23.832298+00:00
-- url     : https://prove2.me/theorems/76df97c0-c832-4361-81af-135657c3196b
-- title:
--   Subring Series: psubst mem
-- statement:
--   The Subring Series construction uses the psubst mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L82-L88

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

theorem GlobalTheory.SubringSeries.psubst_mem {a : MvPowerSeries κ K} (ha : PowerSeries.HasSubst a) (hA : a ∈ intS A κ)
    {f : PowerSeries K} (hf : ∀ n, PowerSeries.coeff n f ∈ A) : f.subst a ∈ intS A κ := by sorry
