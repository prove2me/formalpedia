-- Prove2me | Theorems.hex_7d.hex_f8.Thm_GlobalTheory_CompletedInvariants_eq_zero_of_dvd
-- name    : GlobalTheory.CompletedInvariants.eq_zero_of_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:21:19.70445+00:00
-- url     : https://prove2.me/theorems/7df811f8-ad76-49d2-a291-cc6b00a19dda
-- title:
--   Completed Invariants: eq zero of dvd
-- statement:
--   The Completed Invariants construction uses the eq zero of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompletedLocalisationInvariants.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompletedLocalisationInvariants.lean#L13-L16

import Mathlib
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletedLocalisationInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory
open GlobalTheory.CompletedInvariants

theorem GlobalTheory.CompletedInvariants.eq_zero_of_dvd {R : Type} [CommRing R] (q : R) (h : IsAdicComplete (Ideal.span {q}) R)
    (z : R) (hz : ∀ k : ℕ, q ^ k ∣ z) : z = 0 := by sorry
