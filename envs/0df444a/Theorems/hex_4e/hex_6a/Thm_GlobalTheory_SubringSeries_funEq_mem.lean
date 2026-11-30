-- Prove2me | Theorems.hex_4e.hex_6a.Thm_GlobalTheory_SubringSeries_funEq_mem
-- name    : GlobalTheory.SubringSeries.funEq_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:55:26.348261+00:00
-- url     : https://prove2.me/theorems/4e6a3f6b-e1a6-46b4-9af6-dc676a2206dd
-- title:
--   Subring Series: fun Eq mem
-- statement:
--   The Subring Series construction uses the fun Eq mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L239-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LogSubstExpSubOne.lean#L239-L285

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

theorem GlobalTheory.SubringSeries.funEq_mem [CharZero K] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) {f : PowerSeries K}
    (h1 : PowerSeries.coeff 1 f = 1)
    (hden : ∀ n, ∃ k, p ^ k ∣ n ∧ (p : K) ^ k * PowerSeries.coeff n f ∈ A)
    (hg : ∀ n, PowerSeries.coeff n (f - (p : K)⁻¹ • f.subst (PowerSeries.X ^ q : PowerSeries K)) ∈ A)
    (Ψ : MvPowerSeries κ K →+* MvPowerSeries κ K)
    (hΨ0 : ∀ P, constantCoeff P = 0 → constantCoeff (Ψ P) = 0)
    (hΨf : ∀ P, constantCoeff P = 0 → Ψ (f.subst P) = f.subst (Ψ P))
    (hΨc : ∀ P ∈ intS A κ, ∃ y ∈ intS A κ, Ψ P = P ^ q + p * y)
    (hΨo : ∀ D N, HasOrd (N + 1) D → HasOrd (N + 2) (Ψ D))
    {t : MvPowerSeries κ K} (ht : constantCoeff t = 0)
    (hf : f.subst t - C (p : K)⁻¹ * Ψ (f.subst t) ∈ intS A κ) : t ∈ intS A κ := by sorry
