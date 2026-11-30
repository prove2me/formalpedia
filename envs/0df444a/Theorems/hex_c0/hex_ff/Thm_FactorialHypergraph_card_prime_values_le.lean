-- Prove2me | Theorems.hex_c0.hex_ff.Thm_FactorialHypergraph_card_prime_values_le
-- name    : FactorialHypergraph.card_prime_values_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:03.864865+00:00
-- url     : https://prove2.me/theorems/c0ffb339-070f-4aa4-89d2-74ccf7d215e5
-- title:
--   Factorial Hypergraph: card prime values le
-- statement:
--   **CONDITIONAL** (on `UpperBoundSieveDimOne` only).
--
--   The manuscript's estimate `S_{a,m} ≪ H h(m)/log L + H^{1/2} log L` with `H ≍ L/m`, uniformly
--   for `1 ≤ m ≤ √L` and every root `a` of `f` modulo `m`.  The sieve is applied with
--   `z = H^{1/20}` and `D = H^{1/2}` exactly as in the manuscript.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L315-L461
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L315-L461

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.card_prime_values_le (hs : UpperBoundSieveDimOne) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Real.sqrt L →
      ∀ a : ℕ, a < m → m ∣ fq a →
        (((Tset L m a).filter (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card : ℝ)
          ≤ C * ((L : ℝ) * hFactor m / ((m : ℝ) * Real.log L)
                + Real.sqrt ((L : ℝ) / (m : ℝ)) * Real.log L) := by sorry
