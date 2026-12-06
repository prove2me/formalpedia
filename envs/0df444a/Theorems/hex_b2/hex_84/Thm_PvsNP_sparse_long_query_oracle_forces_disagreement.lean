-- Prove2me | Theorems.hex_b2.hex_84.Thm_PvsNP_sparse_long_query_oracle_forces_disagreement
-- name    : PvsNP.sparse_long_query_oracle_forces_disagreement
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:11:45.535483+00:00
-- url     : https://prove2.me/theorems/b284c798-700b-55b3-a1bb-d56c9fe83e5c
-- title:
--   Sparse higher-rank changes force all oracle verdicts to disagree
-- statement:
--   Each verdict has a nondecreasing query-rank budget. Give each verdict a distinct challenge address with rank above its budget, and a nondecreasing cutoff such that every challenge is assigned before the cutoff for its rank. There is one oracle whose answer at each challenge equals the complement of that verdict evaluated on the final oracle. Among any finite set of addresses of rank at most a given limit, the final oracle differs from the initial oracle at no more addresses than the cutoff for that limit.
-- source:
--   Finite query-prefix diagonalization with address-dependent cutoff and sparse changes.

import Mathlib

set_option autoImplicit false

theorem PvsNP.sparse_long_query_oracle_forces_disagreement {Address : Type} [DecidableEq Address]
    (base : Address → Bool) (challenge : ℕ → Address)
    (verdict : ℕ → (Address → Bool) → Bool) (rank : Address → ℕ)
    (budget stop : ℕ → ℕ) (budgetMono : Monotone budget) (stopMono : Monotone stop)
    (fresh : Function.Injective challenge)
    (beyond : ∀ i, budget i < rank (challenge i))
    (located : ∀ i, i < stop (rank (challenge i)))
    (bounded : ∀ i (x y : Address → Bool),
      (∀ a, rank a ≤ budget i → x a = y a) → verdict i x = verdict i y) :
    ∃ oracle : Address → Bool,
      (∀ i, oracle (challenge i) = !(verdict i oracle)) ∧
      ∀ limit (observed : Finset Address), (∀ a ∈ observed, rank a ≤ limit) →
        (observed.filter (fun a => oracle a ≠ base a)).card ≤ stop limit := by sorry
