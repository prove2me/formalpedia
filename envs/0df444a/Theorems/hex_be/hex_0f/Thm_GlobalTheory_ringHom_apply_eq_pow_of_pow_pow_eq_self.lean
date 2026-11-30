-- Prove2me | Theorems.hex_be.hex_0f.Thm_GlobalTheory_ringHom_apply_eq_pow_of_pow_pow_eq_self
-- name    : GlobalTheory.ringHom_apply_eq_pow_of_pow_pow_eq_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:35:13.396827+00:00
-- url     : https://prove2.me/theorems/be0fbe88-68c7-4288-926c-f6e5b5c0ac0b
-- title:
--   Global Theory: ring Hom apply eq pow of pow pow eq self
-- statement:
--   The Global Theory construction uses the ring Hom apply eq pow of pow pow eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomApplyEqPowOfPowPowEqSelf.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RingHomApplyEqPowOfPowPowEqSelf.lean#L8-L17

import Mathlib
import Definitions.hex_5c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomApplyEqPow
import Definitions.hex_04.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomApplyEqPowOfPowPowEqSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.ringHom_apply_eq_pow_of_pow_pow_eq_self :
    ∀ {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (τ : k →+* k) (N : ℕ), 0 < N →
      ∀ (z : k), z ^ p ^ N = z → ∃ e : ℕ, τ z = z ^ p ^ e := by sorry
