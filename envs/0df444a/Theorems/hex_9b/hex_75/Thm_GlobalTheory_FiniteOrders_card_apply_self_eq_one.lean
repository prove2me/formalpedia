-- Prove2me | Theorems.hex_9b.hex_75.Thm_GlobalTheory_FiniteOrders_card_apply_self_eq_one
-- name    : GlobalTheory.FiniteOrders.card_apply_self_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:33:29.146131+00:00
-- url     : https://prove2.me/theorems/9b7513ee-c44d-42c2-ab9f-9cbe45827df9
-- title:
--   Finite Orders: card apply self eq one
-- statement:
--   The Finite Orders construction uses the card apply self eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L401-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L401-L411

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
universe u

theorem GlobalTheory.FiniteOrders.card_apply_self_eq_one [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {h : V →ₗ[K] V →ₗ⋆[K] K} (hh : ∀ x y, h y x = star (h x y))
    (hnd : ∀ x, (∀ y, h x y = 0) → x = 0) {n : ℕ} (hn : finrank K V = n + 1) :
    (Nat.card {v : V // h v v = 1} : ℤ) = q ^ n * (q ^ (n + 1) - (-1) ^ (n + 1)) := by sorry
