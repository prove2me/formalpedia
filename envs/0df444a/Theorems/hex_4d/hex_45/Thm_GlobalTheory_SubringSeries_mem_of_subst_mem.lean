-- Prove2me | Theorems.hex_4d.hex_45.Thm_GlobalTheory_SubringSeries_mem_of_subst_mem
-- name    : GlobalTheory.SubringSeries.mem_of_subst_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:57:39.3285+00:00
-- url     : https://prove2.me/theorems/4d45a5a5-ccff-4ce9-acdb-415380e57ba9
-- title:
--   Subring Series: mem of subst mem
-- statement:
--   The Subring Series construction uses the mem of subst mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L207-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L207-L237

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

theorem GlobalTheory.SubringSeries.mem_of_subst_mem {f : PowerSeries K} (h1 : PowerSeries.coeff 1 f = 1)
    (T : AddSubgroup (MvPowerSeries κ K))
    (hT : ∀ P ∈ intS A κ, constantCoeff P = 0 → f.subst P ∈ T)
    (hlow : ∀ D ∈ T, ∀ N, HasOrd (N + 1) D → ∀ n : κ →₀ ℕ, n.degree = N + 1 → coeff n D ∈ A)
    {t : MvPowerSeries κ K} (ht : constantCoeff t = 0) (hf : f.subst t ∈ T) : t ∈ intS A κ := by sorry
