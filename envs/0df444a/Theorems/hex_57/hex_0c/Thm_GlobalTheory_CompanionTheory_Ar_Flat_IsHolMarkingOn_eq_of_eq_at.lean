-- Prove2me | Theorems.hex_57.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_IsHolMarkingOn_eq_of_eq_at
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.IsHolMarkingOn.eq_of_eq_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:54:15.044059+00:00
-- url     : https://prove2.me/theorems/570c32ee-03ce-4725-90e6-afdf3c499024
-- title:
--   Is Hol Marking On: eq of eq at
-- statement:
--   The Is Hol Marking On construction uses the eq of eq at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicGroupLawGerm.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicGroupLawGerm.lean#L80-L89

import Mathlib
import Definitions.hex_30.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsConstAddEquivOfRangeEq
import Definitions.hex_49.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicGroupLawGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {n g : ℕ} {Λ : Type} [AddCommGroup Λ] [Countable Λ]
  {Γ : (Fin n → ℂ) → AddSubgroup (Fin g → ℂ)} {Q : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → ℝ}
  {e : Λ → Λ → ℝ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.IsHolMarkingOn.eq_of_eq_at {W : Set (Fin n → ℂ)} (hW : IsOpen W) (hc : IsPreconnected W)
    {P P' : (Fin n → ℂ) → (Λ →+ (Fin g → ℂ))}
    (h : IsHolMarkingOn Γ Q e W P) (h' : IsHolMarkingOn Γ Q e W P')
    {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ W) (h0 : P b₀ = P' b₀) : ∀ b ∈ W, P b = P' b := by sorry
