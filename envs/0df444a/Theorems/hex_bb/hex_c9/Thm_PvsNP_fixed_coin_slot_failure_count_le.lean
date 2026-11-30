-- Prove2me | Theorems.hex_bb.hex_c9.Thm_PvsNP_fixed_coin_slot_failure_count_le
-- name    : PvsNP.fixed_coin_slot_failure_count_le
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T01:23:50.907544+00:00
-- url     : https://prove2.me/theorems/bbc92f05-70db-49a2-aeab-fc710555af6e
-- title:
--   The combined failure count is bounded by the sum of conditional coin-slot caps
-- statement:
--   With finitely many independent coin slots, suppose fixing all other slots leaves at most the prescribed number of failing choices at each particular slot. The count of complete tapes that fail at any slot is bounded by the number of possible other-slot tapes times the sum of the prescribed caps.
-- source:
--   Finite randomized transcript accounting for one-pass circuit fitting.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

theorem PvsNP.fixed_coin_slot_failure_count_le {Seed : Type} [Fintype Seed] [DecidableEq Seed]
    (otherSlots : ℕ) (bad : Fin (otherSlots + 1) → (Fin otherSlots → Seed) → Finset Seed)
    (cap : Fin (otherSlots + 1) → ℕ)
    (fiberBound : ∀ slot rest, (bad slot rest).card ≤ cap slot) :
    ((Finset.univ : Finset (Fin (otherSlots + 1) → Seed)).filter
        (fun tape => ∃ slot : Fin (otherSlots + 1), tape slot ∈ bad slot (slot.removeNth tape))).card ≤
      Fintype.card Seed ^ otherSlots * ∑ slot, cap slot := by sorry
