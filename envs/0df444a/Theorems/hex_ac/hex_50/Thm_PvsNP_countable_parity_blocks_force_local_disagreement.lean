-- Prove2me | Theorems.hex_ac.hex_50.Thm_PvsNP_countable_parity_blocks_force_local_disagreement
-- name    : PvsNP.countable_parity_blocks_force_local_disagreement
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:06:31.60504+00:00
-- url     : https://prove2.me/theorems/ac5077e4-17bd-50e3-b261-9e3dfc622260
-- title:
--   Countably many disjoint parity blocks force disagreement with locally certified predicates
-- statement:
--   Let B_n be pairwise disjoint finite sets of natural-number addresses. Suppose acceptance by predicate A_n on any Boolean assignment has a certificate consisting of at most b_n address values, agreement with which forces acceptance. If each B_n has more than b_n plus the sum of (b_i+1) over i<n addresses, there exists one Boolean assignment for which A_n accepts exactly when B_n has even parity, simultaneously for every n.
-- source:
--   Countable certificate-preserving parity extension in a recorded-oracle diagonal argument.

import Mathlib

open scoped BigOperators

set_option autoImplicit false

theorem PvsNP.countable_parity_blocks_force_local_disagreement (blocks : ℕ → Finset ℕ)
    (accepts : ℕ → (ℕ → Bool) → Prop) (budget : ℕ → ℕ)
    (disjoint : Pairwise (fun i j => Disjoint (blocks i) (blocks j))) :
    let agree := fun (bits : Finset ℕ) (x y : ℕ → Bool) =>
      ∀ a ∈ bits, x a = y a
    let parity := fun (block : Finset ℕ) (oracle : ℕ → Bool) =>
      decide ((∑ a ∈ block, (oracle a).toNat) % 2 = 1)
    (∀ i oracle, accepts i oracle → ∃ reads : Finset ℕ, reads.card ≤ budget i ∧
      ∀ next, agree reads oracle next → accepts i next) →
    (∀ n, (∑ i ∈ Finset.range n, (budget i + 1)) + budget n < (blocks n).card) →
    ∃ oracle : ℕ → Bool, ∀ i, accepts i oracle ↔ parity (blocks i) oracle = false := by sorry
