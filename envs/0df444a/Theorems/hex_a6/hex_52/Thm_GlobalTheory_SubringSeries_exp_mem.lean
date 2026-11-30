-- Prove2me | Theorems.hex_a6.hex_52.Thm_GlobalTheory_SubringSeries_exp_mem
-- name    : GlobalTheory.SubringSeries.exp_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:13:25.46436+00:00
-- url     : https://prove2.me/theorems/a6521669-0f3f-4829-8503-f6b3f9e523aa
-- title:
--   Subring Series: exp mem
-- statement:
--   The Subring Series construction uses the exp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L309-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L309-L357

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

theorem GlobalTheory.SubringSeries.exp_mem [CharZero K] {p : ℕ} [hp : Fact p.Prime] {σ : K →+* K} (hu : ¬ IsUnit (p : A))
    (hσ : ∀ x ∈ A, ∃ y ∈ A, σ x = x ^ p + p * y) (hinv : ∀ n : ℕ, ¬ p ∣ n → (n : K)⁻¹ ∈ A)
    {H : MvPowerSeries κ K} (h0 : constantCoeff H = 0)
    (hH : H - C (p : K)⁻¹ * frob p hp.out.ne_zero σ κ H ∈ intS A κ) :
    (PowerSeries.exp K).subst H ∈ intS A κ := by sorry
