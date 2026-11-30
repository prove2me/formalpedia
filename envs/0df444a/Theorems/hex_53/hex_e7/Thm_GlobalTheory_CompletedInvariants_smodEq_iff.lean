-- Prove2me | Theorems.hex_53.hex_e7.Thm_GlobalTheory_CompletedInvariants_smodEq_iff
-- name    : GlobalTheory.CompletedInvariants.smodEq_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:19:46.284893+00:00
-- url     : https://prove2.me/theorems/53e709d6-ecec-41f5-9543-937a34ef829e
-- title:
--   Completed Invariants: smod Eq iff
-- statement:
--   The Completed Invariants construction uses the smod Eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompletedLocalisationInvariants.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompletedLocalisationInvariants.lean#L8-L11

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

theorem GlobalTheory.CompletedInvariants.smodEq_iff {R : Type} [CommRing R] (q : R) (n : ℕ) (a b : R) :
    a ≡ b [SMOD ((Ideal.span {q}) ^ n • ⊤ : Submodule R R)] ↔ q ^ n ∣ a - b := by sorry
