-- Prove2me | Theorems.hex_65.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Flat_IsHolMarkingOn_mono
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.IsHolMarkingOn.mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:53:00.143319+00:00
-- url     : https://prove2.me/theorems/6536c707-f9d3-451a-9243-3df8c6251047
-- title:
--   Is Hol Marking On: mono
-- statement:
--   The Is Hol Marking On construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicGroupLawGerm.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HolomorphicGroupLawGerm.lean#L19-L21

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
omit [Countable Λ]

theorem GlobalTheory.CompanionTheory.Ar.Flat.IsHolMarkingOn.mono {U V : Set (Fin n → ℂ)} {P : (Fin n → ℂ) → (Λ →+ (Fin g → ℂ))}
    (h : IsHolMarkingOn Γ Q e U P) (hVU : V ⊆ U) : IsHolMarkingOn Γ Q e V P := by sorry
