-- Prove2me | Theorems.hex_b1.hex_5c.Thm_GlobalTheory_torsion_pow_card_succ
-- name    : GlobalTheory.torsion_pow_card_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:43:34.279708+00:00
-- url     : https://prove2.me/theorems/b15cb2af-420d-46a6-848a-8bdee49c52af
-- title:
--   Global Theory: torsion pow card succ
-- statement:
--   The Global Theory construction uses the torsion pow card succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionBySetPowOfDivisibleNumberField.lean#L8-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionBySetPowOfDivisibleNumberField.lean#L8-L106

import Mathlib
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
open Submodule

theorem GlobalTheory.torsion_pow_card_succ {R : Type} [CommRing R] [IsDedekindDomain R]
    (M : Type) [AddCommGroup M] [Module R M] (w0 : Ideal R) (hmax : w0.IsMaximal) (hne : w0 ≠ ⊥)
    (hdiv : ∀ c : R, c ≠ 0 → Function.Surjective (fun g : M => c • g)) (j : ℕ) :
    Nat.card (torsionBySet R M ((w0 ^ (j + 1) : Ideal R) : Set R)) =
      Nat.card (torsionBySet R M ((w0 ^ j : Ideal R) : Set R)) *
        Nat.card (torsionBySet R M ((w0 : Ideal R) : Set R)) := by sorry
