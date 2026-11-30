-- Prove2me | Theorems.hex_68.hex_73.Thm_FactorialHypergraph_sieve_bound_single
-- name    : FactorialHypergraph.sieve_bound_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:49:37.046636+00:00
-- url     : https://prove2.me/theorems/68738a86-8f6c-5ad2-a6bf-5afcb24eadf2
-- title:
--   Factorial Hypergraph: sieve bound single
-- statement:
--   **CONDITIONAL** (on `UpperBoundSieveDimOne`).  The sifted-set estimate for the values of
--   `G_{a,m}` on `T_{a,m}`: with `P = sievePrimes m z` and any level `D ≥ z^10`,
--
--     `#{t ∈ T : G(t) prime, G(t) > L} ≤ C (H · V_m(z) + ∑_{d ∣ ∏P, d ≤ D} ρ(d))`.
--
--   The constant `C` is absolute (it depends only on the three absolute constants fed to the
--   sieve theorem).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L125-L252
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Apply.lean#L125-L252

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply
set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical

theorem FactorialHypergraph.sieve_bound_single (hs : UpperBoundSieveDimOne) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L m a : ℕ) (z D : ℝ), 0 < m → a < m → m ∣ fq a →
      2 ≤ z → z ≤ (L : ℝ) → z ^ (10 : ℕ) ≤ D →
      (((Tset L m a).filter (fun t => Nat.Prime (Gpoly m a t) ∧ L < Gpoly m a t)).card : ℝ)
        ≤ C * (((Tset L m a).card : ℝ) * sieveProduct m z
            + ∑ d ∈ sieveDivisors (sievePrimes m z) with (((d : ℕ) : ℝ) ≤ D),
                (rootCount d : ℝ)) := by sorry
