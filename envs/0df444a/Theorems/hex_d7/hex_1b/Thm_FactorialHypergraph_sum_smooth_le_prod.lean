-- Prove2me | Theorems.hex_d7.hex_1b.Thm_FactorialHypergraph_sum_smooth_le_prod
-- name    : FactorialHypergraph.sum_smooth_le_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:02.305331+00:00
-- url     : https://prove2.me/theorems/d71b98f5-511c-5645-8670-d12881c02e3c
-- title:
--   Factorial Hypergraph: sum smooth le prod
-- statement:
--   **Euler-product majorisation, smooth form.**  For a nonnegative multiplicative `f` with
--   `f 1 = 1`, the sum of `f` over those `1 ≤ m ≤ N` all of whose prime factors lie in a finite
--   set `P` of primes is at most the product over `p ∈ P` of the truncated local sums
--   `∑_{e ≤ E} f(p^e)`, provided `N < 2^(E+1)` (so that every prime power dividing some `m ≤ N`
--   has exponent at most `E`).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L30-L123
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Euler.lean#L30-L123

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sum_smooth_le_prod (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) (N E : ℕ)
    (hE : N < 2 ^ (E + 1)) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ∀ q ∈ m.primeFactors, q ∈ P), f m
        ≤ ∏ p ∈ P, ∑ e ∈ Finset.range (E + 1), f (p ^ e) := by sorry
