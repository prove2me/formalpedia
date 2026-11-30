-- Prove2me | Theorems.hex_be.hex_84.Thm_GlobalTheory_FiniteOrderUnipotent_coprime_order
-- name    : GlobalTheory.FiniteOrderUnipotent.coprime_order
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:50.852133+00:00
-- url     : https://prove2.me/theorems/be84f01c-29a4-5f43-b2b1-5b9e0c46d1cd
-- title:
--   Finite Order Unipotent: coprime order
-- statement:
--   The Finite Order Unipotent construction uses the coprime order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L59-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L59-L83

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]

theorem GlobalTheory.FiniteOrderUnipotent.coprime_order {g : ℕ} (hprim : ∀ x : A, ∃ j : ℕ, g ^ j • x = 0)
    (B : AddMonoid.End A) (n k : ℕ) (hB : B ^ n = 1) (hng : Nat.Coprime n g)
    (hk : ∀ x : A, g • x = 0 → ((B - 1) ^ k) x = 0) : B = 1 := by sorry
