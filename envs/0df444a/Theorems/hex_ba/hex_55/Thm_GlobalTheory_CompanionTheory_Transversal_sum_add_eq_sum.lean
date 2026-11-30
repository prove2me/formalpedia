-- Prove2me | Theorems.hex_ba.hex_55.Thm_GlobalTheory_CompanionTheory_Transversal_sum_add_eq_sum
-- name    : GlobalTheory.CompanionTheory.Transversal.sum_add_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T12:16:19.333016+00:00
-- url     : https://prove2.me/theorems/ba55802e-4909-4d5e-92c4-2caa45c72b59
-- title:
--   Transversal: sum add eq sum
-- statement:
--   The Transversal construction uses the sum add eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetSumsProportionalCard.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetSumsProportionalCard.lean#L7-L38

import Mathlib
import Definitions.hex_9d.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetSumsProportionalCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Transversal

theorem GlobalTheory.CompanionTheory.Transversal.sum_add_eq_sum {X : Type} [AddCommGroup X] {M : Type} [AddCommGroup M]
    {A H : AddSubgroup X} {T : Finset X}
    (hTA : ∀ t ∈ T, t ∈ A) (hT : ∀ a ∈ A, ∃! t, t ∈ T ∧ a - t ∈ H)
    (F : X → M) (hF : ∀ a, ∀ h ∈ H, F (a + h) = F a) {a : X} (ha : a ∈ A) :
    ∑ t ∈ T, F (t + a) = ∑ t ∈ T, F t := by sorry
